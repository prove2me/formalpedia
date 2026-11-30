-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_013_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:24:38.418453+00:00
-- url     : https://prove2.me/submissions/c032e42a-1cb7-4916-8dec-144485b3e68d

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
namespace HlawkaHalfFarEta12CoverPart028
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ)) 3 (1/2 : ℚ)) 1 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 0 (1/4 : ℚ)) 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-9839497109049/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (159881057677899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27560649562676121/317710000000000000 : ℚ), (-26540853173897/185000000000000 : ℚ), (-60593089032754483/152530000000000000 : ℚ)]
          pairSlope := ![(75883182595781/155131835937500 : ℚ), (33823995243/46250000000 : ℚ), (33678789066901/29791015625000 : ℚ)]
          pairLower := ![(61/296 : ℚ), (7/32 : ℚ), (81/176 : ℚ)]
          pairUpper := ![(1439/2816 : ℚ), (109/160 : ℚ), (3743/5120 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90436554311/625000000000 : ℚ),(1446984868977/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(370095040921/1250000000000 : ℚ),(2960760327369/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(35143332649/2500000000000 : ℚ),(140573330597/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(153792572291/1250000000000 : ℚ),(1230340578329/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(81606732963/500000000000 : ℚ),(1632134659261/10000000000000 : ℚ)⟩, ⟨(3547542370987/10000000000000 : ℚ),(886885592747/2500000000000 : ℚ)⟩, ⟨(4292048675319/10000000000000 : ℚ),(107301216883/250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-19545422480399/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (2513847695007/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-26972111519368587/317710000000000000 : ℚ), (-1051204691227/7400000000000 : ℚ), (-15198011534409847/38132500000000000 : ℚ)]
          pairSlope := ![(589481336078921/1241054687500000 : ℚ), (1663525581959/2312500000000 : ℚ), (33460119431761/29791015625000 : ℚ)]
          pairLower := ![(61/296 : ℚ), (7/32 : ℚ), (81/176 : ℚ)]
          pairUpper := ![(1439/2816 : ℚ), (109/160 : ℚ), (3743/5120 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1396101605741/10000000000000 : ℚ),(698050802871/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1428322553981/5000000000000 : ℚ),(2856645107963/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(64949355399/5000000000000 : ℚ),(129898710799/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1183515541843/10000000000000 : ℚ),(295878885461/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1578255801901/10000000000000 : ℚ),(789127900951/5000000000000 : ℚ)⟩, ⟨(217506847757/625000000000 : ℚ),(3480109564113/10000000000000 : ℚ)⟩, ⟨(2112672290547/5000000000000 : ℚ),(845068916219/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-75108867792417/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (208684595613789/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27148045785708477/141770000000000000 : ℚ), (-348350065825989/1285000000000000 : ℚ), (-35740405457534091/66830000000000000 : ℚ)]
          pairSlope := ![(408151001593401/553789062500000 : ℚ), (241818254383/250976562500 : ℚ), (874732818729/652636718750 : ℚ)]
          pairLower := ![(385/1184 : ℚ), (43/128 : ℚ), (381/704 : ℚ)]
          pairUpper := ![(841/1408 : ℚ), (59/80 : ℚ), (1993/2560 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1104542173417/5000000000000 : ℚ),(441816869367/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3864529548403/10000000000000 : ℚ),(966132387101/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(240804377509/5000000000000 : ℚ),(481608755019/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(952842805111/5000000000000 : ℚ),(1905685610223/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(310908097813/1250000000000 : ℚ),(497452956501/2000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(2543266111891/5000000000000 : ℚ),(5086532223783/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-30074340835291/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (82675169963881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13447415625097699/70885000000000000 : ℚ), (-173899742955521/642500000000000 : ℚ), (-18019557503236387/33415000000000000 : ℚ)]
          pairSlope := ![(801257864700227/1107578125000000 : ℚ), (3830602409829/4015625000000 : ℚ), (34927006351589/26105468750000 : ℚ)]
          pairLower := ![(385/1184 : ℚ), (43/128 : ℚ), (381/704 : ℚ)]
          pairUpper := ![(841/1408 : ℚ), (59/80 : ℚ), (1993/2560 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2148167202519/10000000000000 : ℚ),(53704180063/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751592454217/2000000000000 : ℚ),(1878981135543/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(91060455889/2000000000000 : ℚ),(227651139723/5000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1848071929141/10000000000000 : ℚ),(924035964571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1211997410853/5000000000000 : ℚ),(2423994821707/10000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(251162716237/500000000000 : ℚ),(5023254324741/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-96942275734259/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (245057051563893/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-244917857362091/1073625000000000 : ℚ), (-3474986293530299/11810000000000000 : ℚ), (-5676064921430099/7552500000000000 : ℚ)]
          pairSlope := ![(57496942165819/67101562500000 : ℚ), (146872278097467/147625000000000 : ℚ), (19399314136499/11800781250000 : ℚ)]
          pairLower := ![(379/1184 : ℚ), (14/39 : ℚ), (449/704 : ℚ)]
          pairUpper := ![(437/640 : ℚ), (59/80 : ℚ), (1091/1280 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2851243403947/10000000000000 : ℚ),(712810850987/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4538093547479/10000000000000 : ℚ),(113452338687/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(461611128759/10000000000000 : ℚ),(11540278219/250000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(2969059773963/10000000000000 : ℚ),(742264943491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3569553948533/10000000000000 : ℚ),(1784776974267/5000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(6496207798781/10000000000000 : ℚ),(3248103899391/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-39000517679729/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (97544810061391/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19495384207562539/85890000000000000 : ℚ), (-3472889510554073/11810000000000000 : ℚ), (-11516223895010233/15105000000000000 : ℚ)]
          pairSlope := ![(1418047894009/1677539062500 : ℚ), (29101504728699/29525000000000 : ℚ), (19478160369899/11800781250000 : ℚ)]
          pairLower := ![(379/1184 : ℚ), (14/39 : ℚ), (449/704 : ℚ)]
          pairUpper := ![(437/640 : ℚ), (59/80 : ℚ), (1091/1280 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(696437815709/2500000000000 : ℚ),(2785751262837/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(443385500279/1000000000000 : ℚ),(4433855002791/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54506796581/1250000000000 : ℚ),(436054372649/10000000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(2903037361293/10000000000000 : ℚ),(1451518680647/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(437762984151/1250000000000 : ℚ),(3502103873209/10000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(6444521064911/10000000000000 : ℚ),(402782566557/625000000000 : ℚ)⟩] }
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-73965910461119/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (206679454027983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-70547773622384429/327730000000000000 : ℚ), (-2081324624017/17500000000000 : ℚ), (-71298479653316901/113930000000000000 : ℚ)]
            pairSlope := ![(203467337357229/256039062500000 : ℚ), (2370324605721/3828125000000 : ℚ), (1304297900631/890078125000 : ℚ)]
            pairLower := ![(877/2592 : ℚ), (7/32 : ℚ), (419/704 : ℚ)]
            pairUpper := ![(881/1408 : ℚ), (77/128 : ℚ), (4083/5120 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2175467954737/10000000000000 : ℚ),(1087733977369/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1913698648407/5000000000000 : ℚ),(765479459363/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(268073826783/5000000000000 : ℚ),(536147653567/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1231690769221/5000000000000 : ℚ),(2463381538443/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(704932921689/2500000000000 : ℚ),(2819731686757/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(5427694948967/10000000000000 : ℚ),(678461868621/1250000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-29608280283187/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (81857539031081/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2801781274618081/13109200000000000 : ℚ), (-8203756798659/70000000000000 : ℚ), (-36042446368636087/56965000000000000 : ℚ)]
            pairSlope := ![(2001654969495093/2560390625000000 : ℚ), (1159395700003/1914062500000 : ℚ), (16314817837593/11125976562500 : ℚ)]
            pairLower := ![(877/2592 : ℚ), (7/32 : ℚ), (419/704 : ℚ)]
            pairUpper := ![(881/1408 : ℚ), (77/128 : ℚ), (4083/5120 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2114877163083/10000000000000 : ℚ),(528719290771/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(744159445737/2000000000000 : ℚ),(1860398614343/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(253935046631/5000000000000 : ℚ),(507870093263/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2400290191921/10000000000000 : ℚ),(1200145095961/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(550879286777/2000000000000 : ℚ),(1377198216943/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(5366620707847/10000000000000 : ℚ),(670827588481/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-101204520695369/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (251786769098013/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19961670172815747/57974000000000000 : ℚ), (-1182739819293/5000000000000 : ℚ), (-4714275037850057/6241250000000000 : ℚ)]
            pairSlope := ![(467514288238437/452921875000000 : ℚ), (45177707353/52490234375 : ℚ), (15991669115741/9751953125000 : ℚ)]
            pairLower := ![(4537/10368 : ℚ), (43/128 : ℚ), (1847/2816 : ℚ)]
            pairUpper := ![(487/704 : ℚ), (43/64 : ℚ), (2133/2560 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488301774931/5000000000000 : ℚ),(2976603549863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4662717946259/10000000000000 : ℚ),(233135897313/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1073740254229/10000000000000 : ℚ),(107374025423/1000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(3202229554187/10000000000000 : ℚ),(800557388547/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(231079826579/625000000000 : ℚ),(739455445053/2000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(6109805757049/10000000000000 : ℚ),(122196115141/200000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-8149540440641/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (20060692191507/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19973752366370779/57974000000000000 : ℚ), (-1177015502343/5000000000000 : ℚ), (-38257084450691391/49930000000000000 : ℚ)]
            pairSlope := ![(2316155936328531/2264609375000000 : ℚ), (2852009784029/3359375000000 : ℚ), (4013494767029/2437988281250 : ℚ)]
            pairLower := ![(4537/10368 : ℚ), (43/128 : ℚ), (1847/2816 : ℚ)]
            pairUpper := ![(487/704 : ℚ), (43/64 : ℚ), (2133/2560 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(291055015737/1000000000000 : ℚ),(2910550157371/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2279624112671/5000000000000 : ℚ),(4559248225343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(206054887503/2000000000000 : ℚ),(257568609379/2500000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(195963050337/625000000000 : ℚ),(3135408805393/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(907444012389/2500000000000 : ℚ),(3629776049557/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(756789261313/1250000000000 : ℚ),(1210862818101/2000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-35178930478451/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (129444912896211/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7695759710816471/163670000000000000 : ℚ), (-790744205681/15200000000000 : ℚ), (-8697941881/21250000000 : ℚ)]
          pairSlope := ![(231615438798469/639335937500000 : ℚ), (21153575988841/47500000000000 : ℚ), (1526027448401/1328125000000 : ℚ)]
          pairLower := ![(11/76 : ℚ), (1/8 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(1269/2816 : ℚ), (99/184 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206934885167/2000000000000 : ℚ),(258668606459/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(599282004149/2500000000000 : ℚ),(2397128016597/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1162353488539/10000000000000 : ℚ),(58117674427/500000000000 : ℚ)⟩, ⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-13889524390389/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (2022690917159/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1866084007568747/40917500000000000 : ℚ), (-38576915380943/760000000000000 : ℚ), (-69845760325171/170000000000000 : ℚ)]
          pairSlope := ![(11158319281021/31966796875000 : ℚ), (41073326613739/95000000000000 : ℚ), (3033560717803/2656250000000 : ℚ)]
          pairLower := ![(11/76 : ℚ), (1/8 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(1269/2816 : ℚ), (99/184 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(496054442513/5000000000000 : ℚ),(992108885027/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1149256202931/5000000000000 : ℚ),(2298512405863/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(44677582279/400000000000 : ℚ),(69808722311/625000000000 : ℚ)⟩, ⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-56592376467737/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (174617575587531/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4954894744052707/41445000000000000 : ℚ), (-790744205681/15200000000000 : ℚ), (-35225260907083/53125000000000 : ℚ)]
          pairSlope := ![(376678125656921/647578125000000 : ℚ), (21153575988841/47500000000000 : ℚ), (10118427376209/6640625000000 : ℚ)]
          pairLower := ![(37/152 : ℚ), (1/8 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(779/1408 : ℚ), (99/184 : ℚ), (79/96 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(832240830407/5000000000000 : ℚ),(332896332163/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404207350897/1250000000000 : ℚ),(3233658807177/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(352603769/16000000000 : ℚ),(110188677813/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1011332519097/5000000000000 : ℚ),(404533007639/2000000000000 : ℚ)⟩, ⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-22541680565261/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (68817060216553/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9748167359157337/82890000000000000 : ℚ), (-38576915380943/760000000000000 : ℚ), (-33557166620071/50000000000000 : ℚ)]
          pairSlope := ![(18374596660079/32378906250000 : ℚ), (41073326613739/95000000000000 : ℚ), (149079271497/97656250000 : ℚ)]
          pairLower := ![(37/152 : ℚ), (1/8 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(779/1408 : ℚ), (99/184 : ℚ), (79/96 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(805060020187/5000000000000 : ℚ),(12880960323/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3128048191661/10000000000000 : ℚ),(1564024095831/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(102672675363/5000000000000 : ℚ),(205345350727/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(981839979673/5000000000000 : ℚ),(1963679959347/10000000000000 : ℚ)⟩, ⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-74680044151533/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (41586724915839/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2308224933643401/14207500000000000 : ℚ), (-27448432983841/122500000000000 : ℚ), (-548452537749877/796400000000000 : ℚ)]
          pairSlope := ![(626100265229049/887968750000000 : ℚ), (24647064565113/30625000000000 : ℚ), (6109775841999/3888671875000 : ℚ)]
          pairLower := ![(83/304 : ℚ), (65/184 : ℚ), (1523/2560 : ℚ)]
          pairUpper := ![(535/864 : ℚ), (57/92 : ℚ), (41/48 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274558985851/1250000000000 : ℚ),(2196471886809/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240663917337/625000000000 : ℚ),(3850622677393/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(1230302303109/5000000000000 : ℚ),(2460604606219/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2741372846641/10000000000000 : ℚ),(1370686423321/5000000000000 : ℚ)⟩, ⟨(549117104939/2000000000000 : ℚ),(343198190587/1250000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-29899465101811/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (82368921437627/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9133874802890437/56830000000000000 : ℚ), (-109053947877109/490000000000000 : ℚ), (-277813909937853/398200000000000 : ℚ)]
          pairSlope := ![(1228584495987729/1775937500000000 : ℚ), (48502876172657/61250000000000 : ℚ), (6127441330839/3888671875000 : ℚ)]
          pairLower := ![(83/304 : ℚ), (65/184 : ℚ), (1523/2560 : ℚ)]
          pairUpper := ![(535/864 : ℚ), (57/92 : ℚ), (41/48 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2135676078699/10000000000000 : ℚ),(21356760787/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(468005235441/1250000000000 : ℚ),(3744041883529/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(2397534302783/10000000000000 : ℚ),(37461473481/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(107058240151/400000000000 : ℚ),(41819625059/156250000000 : ℚ)⟩, ⟨(335080643579/1250000000000 : ℚ),(2680645148633/10000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-55204505516293/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (171908915804361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4345386583497959/30046000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-683952859268359/1315000000000000 : ℚ)]
            pairSlope := ![(731595796881499/1173671875000000 : ℚ), (68248937852199/115062500000000 : ℚ), (2688635106867/2054687500000 : ℚ)]
            pairLower := ![(377/1312 : ℚ), (41/160 : ℚ), (351/640 : ℚ)]
            pairUpper := ![(771/1408 : ℚ), (43/78 : ℚ), (193/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(405915481737/2500000000000 : ℚ),(1623661926949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3183498440821/10000000000000 : ℚ),(1591749220411/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(172452817939/5000000000000 : ℚ),(344905635879/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(1975346488531/10000000000000 : ℚ),(493836622133/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1967069265327/10000000000000 : ℚ),(122941829083/625000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(2331990797699/5000000000000 : ℚ),(4663981595399/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-21978760219287/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (67718428414109/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-21418100073790209/150230000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-68919303104367/131500000000000 : ℚ)]
            pairSlope := ![(714683291428007/1173671875000000 : ℚ), (16651726027521/28765625000000 : ℚ), (536333611451/410937500000 : ℚ)]
            pairLower := ![(377/1312 : ℚ), (41/160 : ℚ), (351/640 : ℚ)]
            pairUpper := ![(771/1408 : ℚ), (43/78 : ℚ), (193/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1569911444233/10000000000000 : ℚ),(784955722117/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3078110382459/10000000000000 : ℚ),(153905519123/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(81014111877/2500000000000 : ℚ),(324056447509/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(1916900814089/10000000000000 : ℚ),(191690081409/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(381744012973/2000000000000 : ℚ),(954360032433/5000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(287410554459/625000000000 : ℚ),(919713774269/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-79426936658567/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (216160162054893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29533872920939/118824000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-342869023860457/447000000000000 : ℚ)]
            pairSlope := ![(988319814770629/1160390625000000 : ℚ), (68248937852199/115062500000000 : ℚ), (2889738523003/1746093750000 : ℚ)]
            pairLower := ![(1967/5248 : ℚ), (41/160 : ℚ), (1693/2560 : ℚ)]
            pairUpper := ![(445/704 : ℚ), (43/78 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2336086372309/10000000000000 : ℚ),(233608637231/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4002965963979/10000000000000 : ℚ),(200148298199/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17669670431/250000000000 : ℚ),(706786817241/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(1637177942773/5000000000000 : ℚ),(3274355885547/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2898183302319/10000000000000 : ℚ),(36227291279/125000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-6367255499757/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (85725480526389/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6121735029506663/24755000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-1159662979421821/1490000000000000 : ℚ)]
            pairSlope := ![(324648633008183/386796875000000 : ℚ), (16651726027521/28765625000000 : ℚ), (483626267779/291015625000 : ℚ)]
            pairLower := ![(1967/5248 : ℚ), (41/160 : ℚ), (1693/2560 : ℚ)]
            pairUpper := ![(445/704 : ℚ), (43/78 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113700991067/500000000000 : ℚ),(2274019821341/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3896612751199/10000000000000 : ℚ),(4870765939/12500000000 : ℚ)⟩]
            lowerPowers := ![⟨(168236016261/2500000000000 : ℚ),(134588813009/2000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(801838193419/2500000000000 : ℚ),(3207352773677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2832469340043/10000000000000 : ℚ),(708117335011/2500000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-37324709065077/40000000000000 : ℚ), (-17/10 : ℚ), (-134332704507241/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (370141160771529/200000000000000 : ℚ), (27/10 : ℚ), (12037212031653/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12996027968290493/32362000000000000 : ℚ), (-3474986293530299/11810000000000000 : ℚ), (-49984593470549009/47210000000000000 : ℚ)]
          pairSlope := ![(147539909665589/126414062500000 : ℚ), (146872278097467/147625000000000 : ℚ), (1490751045267/737656250000 : ℚ)]
          pairLower := ![(257/592 : ℚ), (14/39 : ℚ), (267/352 : ℚ)]
          pairUpper := ![(993/1280 : ℚ), (59/80 : ℚ), (2371/2560 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395096189727/1000000000000 : ℚ),(3950961897271/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(6854465940213/10000000000000 : ℚ),(3427232970107/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5572783347987/10000000000000 : ℚ),(1393195836997/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(525437214977/5000000000000 : ℚ),(210174885991/2000000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(474149409787/1000000000000 : ℚ),(4741494097871/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5038439556051/10000000000000 : ℚ),(1259609889013/2500000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(1625912931059/2000000000000 : ℚ),(127024447739/156250000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-75996090100837/80000000000000 : ℚ), (-7/4 : ℚ), (-54370385363571/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (29826479404029/16000000000000 : ℚ), (11/4 : ℚ), (120510912337453/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4078199080510573/10113125000000000 : ℚ), (-3472889510554073/11810000000000000 : ℚ), (-25508564797548607/23605000000000000 : ℚ)]
          pairSlope := ![(9173577169367/7900878906250 : ℚ), (29101504728699/29525000000000 : ℚ), (1505692262239/737656250000 : ℚ)]
          pairLower := ![(257/592 : ℚ), (14/39 : ℚ), (267/352 : ℚ)]
          pairUpper := ![(993/1280 : ℚ), (59/80 : ℚ), (2371/2560 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3883598954539/10000000000000 : ℚ),(194179947727/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(6778745319097/10000000000000 : ℚ),(3389372659549/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5477768742611/10000000000000 : ℚ),(1369442185653/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1007932376431/10000000000000 : ℚ),(62995773527/625000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(935284290653/2000000000000 : ℚ),(2338210726633/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4974884665887/10000000000000 : ℚ),(155465145809/312500000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(809844932199/1000000000000 : ℚ),(8098449321991/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-179706847419281/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (361443415057749/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6024660958341043/9490000000000000 : ℚ), (-3474986293530299/11810000000000000 : ℚ), (-1900260358033/1328125000000 : ℚ)]
          pairSlope := ![(45018783165617/29656250000000 : ℚ), (146872278097467/147625000000000 : ℚ), (3228385358033/1328125000000 : ℚ)]
          pairLower := ![(649/1184 : ℚ), (14/39 : ℚ), (619/704 : ℚ)]
          pairUpper := ![(139/160 : ℚ), (59/80 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(528549551233/1000000000000 : ℚ),(5285495512331/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6693396575143/10000000000000 : ℚ),(836674571893/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(986236540401/5000000000000 : ℚ),(1972473080803/10000000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(7065104219969/10000000000000 : ℚ),(706510421997/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-14625667546537/16000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (145526202145973/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12194151153082913/18980000000000000 : ℚ), (-3472889510554073/11810000000000000 : ℚ), (-2437624678021/1660156250000 : ℚ)]
          pairSlope := ![(180462381556863/118625000000000 : ℚ), (29101504728699/29525000000000 : ℚ), (4097780928021/1660156250000 : ℚ)]
          pairLower := ![(649/1184 : ℚ), (14/39 : ℚ), (619/704 : ℚ)]
          pairUpper := ![(139/160 : ℚ), (59/80 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522345269519/1000000000000 : ℚ),(5223452695191/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6614827370271/10000000000000 : ℚ),(206713355321/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(957030412439/5000000000000 : ℚ),(1914060824879/10000000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(7019795688711/10000000000000 : ℚ),(877474461089/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-113941567264087/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (271298674380321/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-86447785161185529/216230000000000000 : ℚ), (-2081324624017/17500000000000 : ℚ), (-183439939869455059/189930000000000000 : ℚ)]
            pairSlope := ![(962814297583017/844648437500000 : ℚ), (2370324605721/3828125000000 : ℚ), (35401676251073/18547851562500 : ℚ)]
            pairLower := ![(197/432 : ℚ), (7/32 : ℚ), (257/352 : ℚ)]
            pairUpper := ![(2085/2816 : ℚ), (77/128 : ℚ), (9203/10240 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3351222566589/10000000000000 : ℚ),(335122256659/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5024049525561/10000000000000 : ℚ),(2512024762781/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(468827123/3906250000 : ℚ),(1200197434881/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1069286909919/2500000000000 : ℚ),(4277147639677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4441996416641/10000000000000 : ℚ),(2220998208321/5000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(7495481844319/10000000000000 : ℚ),(46846761527/62500000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-45976803658363/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (108313866877139/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-86751951849911939/216230000000000000 : ℚ), (-8203756798659/70000000000000 : ℚ), (-93457252215964853/94965000000000000 : ℚ)]
            pairSlope := ![(956861022606687/844648437500000 : ℚ), (1159395700003/1914062500000 : ℚ), (8924215021601/4636962890625 : ℚ)]
            pairLower := ![(197/432 : ℚ), (7/32 : ℚ), (257/352 : ℚ)]
            pairUpper := ![(2085/2816 : ℚ), (77/128 : ℚ), (9203/10240 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3284057404167/10000000000000 : ℚ),(410507175521/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1230839396331/2500000000000 : ℚ),(196934303413/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(923191517/8000000000 : ℚ),(1153989396251/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4210403951477/10000000000000 : ℚ),(2105201975739/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4375743681121/10000000000000 : ℚ),(2187871840561/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(7455573050241/10000000000000 : ℚ),(3727786525121/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-140589655202253/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (61936221156273/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12703038934528419/23627500000000000 : ℚ), (-1182739819293/5000000000000 : ℚ), (-1752662031736349/1644600000000000 : ℚ)]
            pairSlope := ![(497735439177933/369179687500000 : ℚ), (45177707353/52490234375 : ℚ), (4065463999256/2007568359375 : ℚ)]
            pairLower := ![(929/1728 : ℚ), (43/128 : ℚ), (1085/1408 : ℚ)]
            pairUpper := ![(1107/1408 : ℚ), (43/64 : ℚ), (4693/5120 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(516873732361/1250000000000 : ℚ),(4134989858889/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5734835292247/10000000000000 : ℚ),(716854411531/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1871864184687/10000000000000 : ℚ),(116991511543/625000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(4948039126249/10000000000000 : ℚ),(3958431301/8000000000 : ℚ)⟩]
            upperPowers := ![⟨(1044723596773/2000000000000 : ℚ),(2611808991933/5000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(7904740216617/10000000000000 : ℚ),(3952370108309/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-56950843319941/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (124119867995563/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12811351556157691/23627500000000000 : ℚ), (-1177015502343/5000000000000 : ℚ), (-29816391333807211/27410000000000000 : ℚ)]
            pairSlope := ![(99391189818987/73835937500000 : ℚ), (2852009784029/3359375000000 : ℚ), (10950170274857/5353515625000 : ℚ)]
            pairLower := ![(929/1728 : ℚ), (43/128 : ℚ), (1085/1408 : ℚ)]
            pairUpper := ![(1107/1408 : ℚ), (43/64 : ℚ), (4693/5120 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2033958689997/5000000000000 : ℚ),(813583475999/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352613261351/625000000000 : ℚ),(5641812181617/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(362934229003/2000000000000 : ℚ),(226833893127/1250000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(610498346891/1250000000000 : ℚ),(4883986775129/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(206447034109/400000000000 : ℚ),(2580587926363/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(7870396850089/10000000000000 : ℚ),(787039685009/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-1512708953417/1600000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (373212012137967/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3955659538427603/5147500000000000 : ℚ), (-167589562126647/865000000000000 : ℚ), (-519590259831/371093750000 : ℚ)]
            pairSlope := ![(539944355401209/321718750000000 : ℚ), (5385850572109/6757812500000 : ℚ), (890684009831/371093750000 : ℚ)]
            pairLower := ![(461/736 : ℚ), (2/7 : ℚ), (609/704 : ℚ)]
            pairUpper := ![(155/176 : ℚ), (43/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1390357493949/2500000000000 : ℚ),(5561429975797/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(691133355811/1000000000000 : ℚ),(6911333558111/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(565525764489/2000000000000 : ℚ),(1413814411223/5000000000000 : ℚ)⟩, ⟨(339638004249/10000000000000 : ℚ),(1358552017/40000000000 : ℚ)⟩, ⟨(6761149055159/10000000000000 : ℚ),(169028726379/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(7095963647751/10000000000000 : ℚ),(886995455969/1250000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-77018621287451/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (150406209153761/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16060885785147679/20590000000000000 : ℚ), (-332774628855339/1730000000000000 : ℚ), (-1066035739757/742187500000 : ℚ)]
            pairSlope := ![(542529738550393/321718750000000 : ℚ), (4243361164273/5406250000000 : ℚ), (1808223239757/742187500000 : ℚ)]
            pairLower := ![(461/736 : ℚ), (2/7 : ℚ), (609/704 : ℚ)]
            pairUpper := ![(155/176 : ℚ), (43/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5501330091959/10000000000000 : ℚ),(137533252299/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10938633393/16000000000 : ℚ),(3418322935313/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(690563411349/2500000000000 : ℚ),(2762253645397/10000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(6712321382259/10000000000000 : ℚ),(335616069113/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3525513141079/5000000000000 : ℚ),(7051026282159/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-1318114741909/1600000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (342217647474777/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-24486021743086857/38095000000000000 : ℚ), (-1056050095681871/8790000000000000 : ℚ), (-34236795479/24414062500 : ℚ)]
            pairSlope := ![(3593366934215157/2380937500000000 : ℚ), (171601522560089/274687500000000 : ℚ), (58650857979/24414062500 : ℚ)]
            pairLower := ![(1487/2592 : ℚ), (7/32 : ℚ), (97/112 : ℚ)]
            pairUpper := ![(37/44 : ℚ), (43/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2423005040273/5000000000000 : ℚ),(4846010080547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50698910737/80000000000 : ℚ),(3168681921063/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1115308794937/5000000000000 : ℚ),(17844940719/80000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(6782581505151/10000000000000 : ℚ),(52988918009/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(1291032849823/5000000000000 : ℚ),(2582065699647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-66940065421933/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (137564098375341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24776853640146233/38095000000000000 : ℚ), (-1040901233505997/8790000000000000 : ℚ), (-6743521988029/4687500000000 : ℚ)]
            pairSlope := ![(3599684660014443/2380937500000000 : ℚ), (83959969091243/137343750000000 : ℚ), (11431021988029/4687500000000 : ℚ)]
            pairLower := ![(1487/2592 : ℚ), (7/32 : ℚ), (97/112 : ℚ)]
            pairUpper := ![(37/44 : ℚ), (43/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2390716622211/5000000000000 : ℚ),(4781433244423/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250582712503/2000000000000 : ℚ),(1563228390629/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33898380261/156250000000 : ℚ),(433899267341/2000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1346798743541/2000000000000 : ℚ),(3366996858853/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(125906397603/500000000000 : ℚ),(2518127952061/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-103666369825609/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (51125193076149/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3376375338575243/12175000000000000 : ℚ), (-5613139320431/50000000000000 : ℚ), (-2821558869367/2382812500000 : ℚ)]
          pairSlope := ![(5917605187702689/6087500000000000 : ℚ), (38314369266667/68750000000000 : ℚ), (5204371369367/2382812500000 : ℚ)]
          pairLower := ![(13/38 : ℚ), (11/46 : ℚ), (195/256 : ℚ)]
          pairUpper := ![(239/324 : ℚ), (99/184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1524505438611/5000000000000 : ℚ),(3049010877223/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4733814173717/10000000000000 : ℚ),(2366907086859/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(3281966399/156250000000 : ℚ),(210045849537/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2198734593281/5000000000000 : ℚ),(4397469186563/10000000000000 : ℚ)⟩, ⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-41757491153277/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (101878202746507/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6743901158066739/24350000000000000 : ℚ), (-55146758221/500000000000 : ℚ), (-2886380000111/2382812500000 : ℚ)]
          pairSlope := ![(5859812009318211/6087500000000000 : ℚ), (3733129348249/6875000000000 : ℚ), (5269192500111/2382812500000 : ℚ)]
          pairLower := ![(13/38 : ℚ), (11/46 : ℚ), (195/256 : ℚ)]
          pairUpper := ![(239/324 : ℚ), (99/184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1491338969759/5000000000000 : ℚ),(2982677939519/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72356678087/156250000000 : ℚ),(4630827397569/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(195544608883/10000000000000 : ℚ),(48886152221/2500000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4331072458861/10000000000000 : ℚ),(2165536229431/5000000000000 : ℚ)⟩, ⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-130697143223881/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (295776363021543/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8779421762616203/21125000000000000 : ℚ), (-27448432983841/122500000000000 : ℚ), (-318364303254/253173828125 : ℚ)]
          pairSlope := ![(6291361321198767/5281250000000000 : ℚ), (24647064565113/30625000000000 : ℚ), (571538131379/253173828125 : ℚ)]
          pairLower := ![(67/152 : ℚ), (65/184 : ℚ), (4083/5120 : ℚ)]
          pairUpper := ![(127/162 : ℚ), (57/92 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(384403362423/1000000000000 : ℚ),(3844033624231/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2738670027977/5000000000000 : ℚ),(1095468011191/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(136878202337/1250000000000 : ℚ),(1095025618697/10000000000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(5427694948967/10000000000000 : ℚ),(678461868621/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(549117104939/2000000000000 : ℚ),(343198190587/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-10574408481047/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (118386793820229/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8821374320251151/21125000000000000 : ℚ), (-109053947877109/490000000000000 : ℚ), (-325998583394/253173828125 : ℚ)]
          pairSlope := ![(3131251376249907/2640625000000000 : ℚ), (48502876172657/61250000000000 : ℚ), (579172411519/253173828125 : ℚ)]
          pairLower := ![(67/152 : ℚ), (65/184 : ℚ), (4083/5120 : ℚ)]
          pairUpper := ![(127/162 : ℚ), (57/92 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(755314891503/2000000000000 : ℚ),(944143614379/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5381217900919/10000000000000 : ℚ),(134530447523/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1051080165031/10000000000000 : ℚ),(131385020629/1250000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(5366620707847/10000000000000 : ℚ),(670827588481/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(335080643579/1250000000000 : ℚ),(2680645148633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-82103201154871/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (220717852271829/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-85120113346881223/333110000000000000 : ℚ), (-41385950770673/1030000000000000 : ℚ), (-414693777073813/425000000000000 : ℚ)]
            pairSlope := ![(1142222740817983/1301210937500000 : ℚ), (45139950697569/128750000000000 : ℚ), (797009826899/415039062500 : ℚ)]
            pairLower := ![(241/656 : ℚ), (1/8 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(1847/2816 : ℚ), (71/156 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(482960006793/2000000000000 : ℚ),(1207400016983/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4087367634663/10000000000000 : ℚ),(510920954333/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(334792448027/5000000000000 : ℚ),(133916979211/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3202229554187/10000000000000 : ℚ),(800557388547/2500000000000 : ℚ)⟩, ⟨(596940617251/5000000000000 : ℚ),(1193881234503/10000000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-6585838524431/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (17517343724749/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-84762077472251633/333110000000000000 : ℚ), (-5012502112787/128750000000000 : ℚ), (-422624588806263/425000000000000 : ℚ)]
            pairSlope := ![(35213563922504/40662841796875 : ℚ), (43483311073059/128750000000000 : ℚ), (3215178576251/1660156250000 : ℚ)]
            pairLower := ![(241/656 : ℚ), (1/8 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(1847/2816 : ℚ), (71/156 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(470417037459/2000000000000 : ℚ),(73502662103/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3981214482897/10000000000000 : ℚ),(1990607241449/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39805338929/625000000000 : ℚ),(127377084573/2000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(195963050337/625000000000 : ℚ),(3135408805393/10000000000000 : ℚ)⟩, ⟨(1147804210401/10000000000000 : ℚ),(573902105201/5000000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-21888148190163/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (264500904156957/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11404507186253017/29366000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-1977158305896407/1840000000000000 : ℚ)]
            pairSlope := ![(636337234445407/573554687500000 : ℚ), (68248937852199/115062500000000 : ℚ), (2925528079881/1437500000000 : ℚ)]
            pairLower := ![(1213/2624 : ℚ), (41/160 : ℚ), (991/1280 : ℚ)]
            pairUpper := ![(1009/1408 : ℚ), (43/78 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3218845322081/10000000000000 : ℚ),(1609422661041/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979632978359/2000000000000 : ℚ),(1224541222949/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(311287605023/2500000000000 : ℚ),(1245150420093/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(1002217414419/2000000000000 : ℚ),(156596471003/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(2033522514803/5000000000000 : ℚ),(4067045029607/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(992076893997/1250000000000 : ℚ),(7936615151977/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-44127718969513/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (105521126101391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-57178737678423919/146830000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-504607008661981/460000000000000 : ℚ)]
            pairSlope := ![(1263620855716043/1147109375000000 : ℚ), (16651726027521/28765625000000 : ℚ), (738835940981/359375000000 : ℚ)]
            pairLower := ![(1213/2624 : ℚ), (41/160 : ℚ), (991/1280 : ℚ)]
            pairUpper := ![(1009/1408 : ℚ), (43/78 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(393997490799/1250000000000 : ℚ),(3151979926393/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(479641482279/1000000000000 : ℚ),(4796414822791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(299506792803/2500000000000 : ℚ),(1198027171213/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(309211153329/625000000000 : ℚ),(989475690653/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(799969450081/2000000000000 : ℚ),(1999923625203/5000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1975680554297/2500000000000 : ℚ),(7902722217189/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-119353171550659/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (279341735092983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8951649322283089/20800000000000000 : ℚ), (-41385950770673/1030000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(775106844585777/650000000000000 : ℚ), (45139950697569/128750000000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(617/1312 : ℚ), (1/8 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(267/352 : ℚ), (71/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3510387398547/10000000000000 : ℚ),(877596849637/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2586497547157/5000000000000 : ℚ),(1034599018863/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(163026648827/1250000000000 : ℚ),(1304213190617/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(474149409787/1000000000000 : ℚ),(4741494097871/10000000000000 : ℚ)⟩, ⟨(596940617251/5000000000000 : ℚ),(1193881234503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-1928074109571/3200000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (111620868253653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1124386493119079/2600000000000000 : ℚ), (-5012502112787/128750000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(96415044122287/81250000000000 : ℚ), (43483311073059/128750000000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(617/1312 : ℚ), (1/8 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(267/352 : ℚ), (71/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27543915851/80000000000 : ℚ),(107593421293/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5073675829711/10000000000000 : ℚ),(317104739357/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1255932083073/10000000000000 : ℚ),(627966041537/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(935284290653/2000000000000 : ℚ),(2338210726633/5000000000000 : ℚ)⟩, ⟨(1147804210401/10000000000000 : ℚ),(573902105201/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-29149628499547/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (316787619490893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-82460015399594607/145130000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-326886125457/225781250000 : ℚ)]
            pairSlope := ![(1581895972897537/1133828125000000 : ℚ), (68248937852199/115062500000000 : ℚ), (552667375457/225781250000 : ℚ)]
            pairLower := ![(2885/5248 : ℚ), (41/160 : ℚ), (2271/2560 : ℚ)]
            pairUpper := ![(141/176 : ℚ), (43/78 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4286710073461/10000000000000 : ℚ),(2143355036731/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5866437397979/10000000000000 : ℚ),(293321869899/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(79518900661/400000000000 : ℚ),(993986258263/5000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(3618331561357/5000000000000 : ℚ),(1447332624543/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(686937798739/1250000000000 : ℚ),(5495502389913/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-11815976713203/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (127052906617461/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-83247006427162407/145130000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-1677643994717/1128906250000 : ℚ)]
            pairSlope := ![(1580995691659439/1133828125000000 : ℚ), (16651726027521/28765625000000 : ℚ), (2806550244717/1128906250000 : ℚ)]
            pairLower := ![(2885/5248 : ℚ), (41/160 : ℚ), (2271/2560 : ℚ)]
            pairUpper := ![(141/176 : ℚ), (43/78 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(843998336657/2000000000000 : ℚ),(2109995841643/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231005284759/400000000000 : ℚ),(90236439359/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(385876180623/2000000000000 : ℚ),(482345225779/2500000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(3596724877641/5000000000000 : ℚ),(7193449755283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(339682161719/625000000000 : ℚ),(1086982917501/2000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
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
      (∀ i, u i ∈ Set.Icc ((![0,3/4,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,3/4,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,3/4,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart028
end

section
namespace HlawkaHalfFarEta12CoverPart047
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 3 (3/4 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ)) 0 (31/32 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (61/64 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (61/64 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (7/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (7/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-586339483511/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (9829229056443/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(82088839304451/160015000000000000 : ℚ), (2021552385343/6170000000000000 : ℚ), (-1497787176166243/1270000000000000 : ℚ)]
        pairSlope := ![(-40680961113001/2500234375000000 : ℚ), (-5687229771597/771250000000000 : ℚ), (533674001371/248046875000 : ℚ)]
        pairLower := ![(-287/2768 : ℚ), (-5/68 : ℚ), (23/28 : ℚ)]
        pairUpper := ![(39/1408 : ℚ), (11/344 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689811157/400000000000 : ℚ),(8622639463/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11376422519/625000000000 : ℚ),(36404552061/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(22000507017/10000000000000 : ℚ),(11000253509/5000000000000 : ℚ)⟩, ⟨(1087313951/1250000000000 : ℚ),(8698511609/10000000000000 : ℚ)⟩, ⟨(117589479577/200000000000 : ℚ),(5879473978851/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(12464569/200000000000 : ℚ),(623228451/10000000000000 : ℚ)⟩, ⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-214597908571/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (3559390222883/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(4552840956267/10000937500000000 : ℚ), (440021966711/1542500000000000 : ℚ), (-47861388279921/39687500000000 : ℚ)]
        pairSlope := ![(-36390237592621/2500234375000000 : ℚ), (-2507722699779/385625000000000 : ℚ), (5399676137107/2480468750000 : ℚ)]
        pairLower := ![(-287/2768 : ℚ), (-5/68 : ℚ), (23/28 : ℚ)]
        pairUpper := ![(39/1408 : ℚ), (11/344 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15328422039/10000000000000 : ℚ),(383210551/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40447616169/2500000000000 : ℚ),(161790464677/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(19643482311/10000000000000 : ℚ),(2455435289/1250000000000 : ℚ)⟩, ⟨(7634278551/10000000000000 : ℚ),(954284819/1250000000000 : ℚ)⟩, ⟨(1164385955667/2000000000000 : ℚ),(181935305573/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(130229801/2500000000000 : ℚ),(104183841/2000000000000 : ℚ)⟩, ⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-2634436911577/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (25314953400873/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(16015714510197/38803750000000000 : ℚ), (-1737810313/9953125000000 : ℚ), (-430273134191801/354000000000000 : ℚ)]
        pairSlope := ![(22245577939387/1212617187500000 : ℚ), (19071015292779/756437500000000 : ℚ), (7576662054787/3457031250000 : ℚ)]
        pairLower := ![(-463/22144 : ℚ), (19/2720 : ℚ), (187/224 : ℚ)]
        pairUpper := ![(75/704 : ℚ), (19/172 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38741719287/5000000000000 : ℚ),(3099337543/400000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(468795433349/10000000000000 : ℚ),(9375908667/200000000000 : ℚ)⟩]
        lowerPowers := ![⟨(291660273/10000000000000 : ℚ),(145830137/5000000000000 : ℚ)⟩, ⟨(1511119/1000000000000 : ℚ),(15111191/10000000000000 : ℚ)⟩, ⟨(614189925037/1000000000000 : ℚ),(6141899250371/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-991398361993/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (9425780649857/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(114025028612633/310430000000000000 : ℚ), (-997380010443/6370000000000000 : ℚ), (-2201081675897951/1770000000000000 : ℚ)]
        pairSlope := ![(3981727452087/242523437500000 : ℚ), (427078309143/18910937500000 : ℚ), (767012072351/345703125000 : ℚ)]
        pairLower := ![(-463/22144 : ℚ), (19/2720 : ℚ), (187/224 : ℚ)]
        pairUpper := ![(75/704 : ℚ), (19/172 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8851771089/1250000000000 : ℚ),(70814168713/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(428444574993/10000000000000 : ℚ),(214222287497/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(12018867/500000000000 : ℚ),(240377341/10000000000000 : ℚ)⟩, ⟨(147373/125000000000 : ℚ),(11789841/10000000000000 : ℚ)⟩, ⟨(380419162301/625000000000 : ℚ),(6086706596817/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/32 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-5/32 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (121/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-979271921927/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (2715201545589/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(358151554411959/1088830000000000000 : ℚ), (10720349528731/43922000000000000 : ℚ), (-612874553244091/426250000000000 : ℚ)]
            pairSlope := ![(-685823946603/85064843750000 : ℚ), (-130687982422869/27451250000000000 : ℚ), (1011962088102/416259765625 : ℚ)]
            pairLower := ![(-167/2208 : ℚ), (-42/683 : ℚ), (821/896 : ℚ)]
            pairUpper := ![(455/14848 : ℚ), (11/344 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28802115349/10000000000000 : ℚ),(576042307/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251407550517/10000000000000 : ℚ),(125703775259/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2346804943/2500000000000 : ℚ),(9387219773/10000000000000 : ℚ)⟩, ⟨(2684152511/5000000000000 : ℚ),(5368305023/10000000000000 : ℚ)⟩, ⟨(1579519143323/2000000000000 : ℚ),(987199464577/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(818704697/10000000000000 : ℚ),(409352349/5000000000000 : ℚ)⟩, ⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-361830126893/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4963103145033/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(39039262311841/136103750000000000 : ℚ), (23126935976961/109805000000000000 : ℚ), (-5031645186074909/3410000000000000 : ℚ)]
            pairSlope := ![(-3026547411447/425324218750000 : ℚ), (-28608228331531/6862812500000000 : ℚ), (822028919901/333007812500 : ℚ)]
            pairLower := ![(-167/2208 : ℚ), (-42/683 : ℚ), (821/896 : ℚ)]
            pairUpper := ![(455/14848 : ℚ), (11/344 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12922504531/5000000000000 : ℚ),(25845009063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225595597501/10000000000000 : ℚ),(112797798751/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(330014367/400000000000 : ℚ),(1031294897/1250000000000 : ℚ)⟩, ⟨(4669588529/10000000000000 : ℚ),(466958853/1000000000000 : ℚ)⟩, ⟨(786315172039/1000000000000 : ℚ),(7863151720391/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34388597/500000000000 : ℚ),(687771941/10000000000000 : ℚ)⟩, ⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-1248555453813/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (15819795201897/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(311020930003/872500000000000 : ℚ), (10720349528731/43922000000000000 : ℚ), (-4701823495339/2929687500000 : ℚ)]
            pairSlope := ![(-47693800983/13632812500000 : ℚ), (-130687982422869/27451250000000000 : ℚ), (7631510995339/2929687500000 : ℚ)]
            pairLower := ![(-93/1472 : ℚ), (-42/683 : ℚ), (1717/1792 : ℚ)]
            pairUpper := ![(5/116 : ℚ), (11/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9180554807/2500000000000 : ℚ),(36722219229/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58591834081/2000000000000 : ℚ),(146479585203/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(231000471/400000000000 : ℚ),(90234559/156250000000 : ℚ)⟩, ⟨(2684152511/5000000000000 : ℚ),(5368305023/10000000000000 : ℚ)⟩, ⟨(4454892071761/5000000000000 : ℚ),(8909784143523/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-92681497319/16000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5809461381229/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(13995607012459/45370000000000000 : ℚ), (23126935976961/109805000000000000 : ℚ), (-4835005379251/2929687500000 : ℚ)]
            pairSlope := ![(-68213394319/22153320312500 : ℚ), (-28608228331531/6862812500000000 : ℚ), (7764692879251/2929687500000 : ℚ)]
            pairLower := ![(-93/1472 : ℚ), (-42/683 : ℚ), (1717/1792 : ℚ)]
            pairUpper := ![(5/116 : ℚ), (11/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6620106951/2000000000000 : ℚ),(8275133689/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264066426419/10000000000000 : ℚ),(13203321321/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100603161/200000000000 : ℚ),(5030158051/10000000000000 : ℚ)⟩, ⟨(4669588529/10000000000000 : ℚ),(466958853/1000000000000 : ℚ)⟩, ⟨(4445379080053/5000000000000 : ℚ),(8890758160107/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-853999099407/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (12454984259073/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(9712963808116937/32415015000000000000 : ℚ), (79664688279251/349210000000000000 : ℚ), (-3806448725905961/2645000000000000 : ℚ)]
            pairSlope := ![(-1224730574882683/126621152343750000 : ℚ), (-127056827758581/21825625000000000 : ℚ), (6282942731087/2583007812500 : ℚ)]
            pairLower := ![(-439/5536 : ℚ), (-22/343 : ℚ), (1291/1408 : ℚ)]
            pairUpper := ![(9175/356864 : ℚ), (31/1104 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25117620569/10000000000000 : ℚ),(2511762057/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(230647856649/10000000000000 : ℚ),(4612957133/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(426662797/400000000000 : ℚ),(5333284963/5000000000000 : ℚ)⟩, ⟨(3007579517/5000000000000 : ℚ),(1203031807/2000000000000 : ℚ)⟩, ⟨(7911770593469/10000000000000 : ℚ),(791177059347/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(254829091/5000000000000 : ℚ),(509658183/10000000000000 : ℚ)⟩, ⟨(646636291/10000000000000 : ℚ),(161659073/2500000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-314744380563/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (908350695989/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(16993377171269629/64830030000000000000 : ℚ), (68888111046297/349210000000000000 : ℚ), (-7812776744779231/5290000000000000 : ℚ)]
            pairSlope := ![(-540960691431527/63310576171875000 : ℚ), (-2782311666603/545640625000000 : ℚ), (637973809671/258300781250 : ℚ)]
            pairLower := ![(-439/5536 : ℚ), (-22/343 : ℚ), (1291/1408 : ℚ)]
            pairUpper := ![(9175/356864 : ℚ), (31/1104 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22481741467/10000000000000 : ℚ),(5620435367/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206443339997/10000000000000 : ℚ),(103221669999/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4698488963/5000000000000 : ℚ),(9396977927/10000000000000 : ℚ)⟩, ⟨(327705371/625000000000 : ℚ),(5243285937/10000000000000 : ℚ)⟩, ⟨(19693815919/25000000000 : ℚ),(7877526367601/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26525537/625000000000 : ℚ),(424408593/10000000000000 : ℚ)⟩, ⟨(67606697/1250000000000 : ℚ),(540853577/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-1096207419793/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (583011696303/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(54680419958651/161979000000000000 : ℚ), (79664688279251/349210000000000000 : ℚ), (-7337974861663/4570312500000 : ℚ)]
            pairSlope := ![(-25799601316331/5061843750000000 : ℚ), (-127056827758581/21825625000000000 : ℚ), (11908287361663/4570312500000 : ℚ)]
            pairLower := ![(-743/11072 : ℚ), (-22/343 : ℚ), (2699/2816 : ℚ)]
            pairUpper := ![(211/5576 : ℚ), (31/1104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16120697349/5000000000000 : ℚ),(32241394699/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134956411181/5000000000000 : ℚ),(269912822363/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(849511773/1250000000000 : ℚ),(1359218837/2000000000000 : ℚ)⟩, ⟨(3007579517/5000000000000 : ℚ),(1203031807/2000000000000 : ℚ)⟩, ⟨(4458714210833/5000000000000 : ℚ),(8917428421667/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1447075409/10000000000000 : ℚ),(144707541/1000000000000 : ℚ)⟩, ⟨(646636291/10000000000000 : ℚ),(161659073/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-405883476093/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5339562968883/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(474018634605077/1619790000000000000 : ℚ), (68888111046297/349210000000000000 : ℚ), (-838431746413/507812500000 : ℚ)]
            pairSlope := ![(-14195027679587/3163652343750000 : ℚ), (-2782311666603/545640625000000 : ℚ), (1346244246413/507812500000 : ℚ)]
            pairLower := ![(-743/11072 : ℚ), (-22/343 : ℚ), (2699/2816 : ℚ)]
            pairUpper := ![(211/5576 : ℚ), (31/1104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14495838431/5000000000000 : ℚ),(28991676863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60676851919/2500000000000 : ℚ),(242707407677/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2968708323/5000000000000 : ℚ),(5937416647/10000000000000 : ℚ)⟩, ⟨(327705371/625000000000 : ℚ),(5243285937/10000000000000 : ℚ)⟩, ⟨(4344984099/4882812500 : ℚ),(8898527434753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(614269783/5000000000000 : ℚ),(1228539567/10000000000000 : ℚ)⟩, ⟨(67606697/1250000000000 : ℚ),(540853577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (121/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-955058232571/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (13363672695579/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(7248647103811/20046000000000000 : ℚ), (790406043669/3820000000000000 : ℚ), (-71246014892112699/50121250000000000 : ℚ)]
            pairSlope := ![(-1762355795167/391523437500000 : ℚ), (-1660028544759/191000000000000 : ℚ), (9451906704933/3915722656250 : ℚ)]
            pairLower := ![(-1481/22304 : ℚ), (-49/676 : ℚ), (51/56 : ℚ)]
            pairUpper := ![(115/2816 : ℚ), (7/340 : ℚ), (108311/112640 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5617989603/2000000000000 : ℚ),(1755621751/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1933401721/78125000000 : ℚ),(247475420289/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41280527/62500000000 : ℚ),(6604884321/10000000000000 : ℚ)⟩, ⟨(8368995551/10000000000000 : ℚ),(261531111/312500000000 : ℚ)⟩, ⟨(7768403988263/10000000000000 : ℚ),(971050498533/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1777771799/10000000000000 : ℚ),(8888859/50000000000 : ℚ)⟩, ⟨(279750989/10000000000000 : ℚ),(27975099/1000000000000 : ℚ)⟩, ⟨(8995924339553/10000000000000 : ℚ),(4497962169777/5000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-70543972161/16000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4883213297391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(82466723452567/263103750000000000 : ℚ), (275501856003/1528000000000000 : ℚ), (-584800799860862169/400970000000000000 : ℚ)]
            pairSlope := ![(-32602070190019/8221992187500000 : ℚ), (-20425428472007/2674000000000000 : ℚ), (95953751905319/39157226562500 : ℚ)]
            pairLower := ![(-1481/22304 : ℚ), (-49/676 : ℚ), (51/56 : ℚ)]
            pairUpper := ![(115/2816 : ℚ), (7/340 : ℚ), (108311/112640 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2519427577/1000000000000 : ℚ),(25194275771/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22196424079/1000000000000 : ℚ),(221964240791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5767317103/10000000000000 : ℚ),(360457319/625000000000 : ℚ)⟩, ⟨(458739169/625000000000 : ℚ),(1467965341/2000000000000 : ℚ)⟩, ⟨(3866080692451/5000000000000 : ℚ),(7732161384903/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(757529023/5000000000000 : ℚ),(1515058047/10000000000000 : ℚ)⟩, ⟨(46076829/2000000000000 : ℚ),(115192073/5000000000000 : ℚ)⟩, ⟨(8978314007049/10000000000000 : ℚ),(179566280141/200000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-247819735009/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (15744245588379/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6102982402693/16447812500000000 : ℚ), (790406043669/3820000000000000 : ℚ), (-39965387543/25000000000 : ℚ)]
            pairSlope := ![(989476852529/8223906250000000 : ℚ), (-1660028544759/191000000000000 : ℚ), (64965387543/25000000000 : ℚ)]
            pairLower := ![(-2377/44608 : ℚ), (-49/676 : ℚ), (107/112 : ℚ)]
            pairUpper := ![(19/352 : ℚ), (7/340 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9111019669/2500000000000 : ℚ),(36444078677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4555626617/156250000000 : ℚ),(291560103489/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1823200219/5000000000000 : ℚ),(3646400439/10000000000000 : ℚ)⟩, ⟨(8368995551/10000000000000 : ℚ),(261531111/312500000000 : ℚ)⟩, ⟨(4419951896937/5000000000000 : ℚ),(70719230351/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(151018281/400000000000 : ℚ),(1887728513/5000000000000 : ℚ)⟩, ⟨(279750989/10000000000000 : ℚ),(27975099/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-459832809363/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (1156180701907/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(168719132631297/526330000000000000 : ℚ), (275501856003/1528000000000000 : ℚ), (-256840689529/156250000000 : ℚ)]
            pairSlope := ![(870654943917/8223906250000000 : ℚ), (-20425428472007/2674000000000000 : ℚ), (413090689529/156250000000 : ℚ)]
            pairLower := ![(-2377/44608 : ℚ), (-49/676 : ℚ), (107/112 : ℚ)]
            pairUpper := ![(19/352 : ℚ), (7/340 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32845200667/10000000000000 : ℚ),(8211300167/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131384170671/5000000000000 : ℚ),(262768341343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3149163299/10000000000000 : ℚ),(31491633/100000000000 : ℚ)⟩, ⟨(458739169/625000000000 : ℚ),(1467965341/2000000000000 : ℚ)⟩, ⟨(8819740887059/10000000000000 : ℚ),(440987044353/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(65254441/200000000000 : ℚ),(3262722051/10000000000000 : ℚ)⟩, ⟨(46076829/2000000000000 : ℚ),(115192073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-834733349131/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (12277325637693/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(943127684775059/2779147500000000000 : ℚ), (15992779075687/85130000000000000 : ℚ), (-72106667645588841/50615000000000000 : ℚ)]
            pairSlope := ![(-8805235400489/1357005615234375 : ℚ), (-98698005427941/10641250000000000 : ℚ), (119475651271383/49428710937500 : ℚ)]
            pairLower := ![(-797/11168 : ℚ), (-5/68 : ℚ), (321/352 : ℚ)]
            pairUpper := ![(3125/90112 : ℚ), (99/5464 : ℚ), (17729/18432 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4910196171/2000000000000 : ℚ),(3068872607/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227357882179/10000000000000 : ℚ),(11367894109/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8024239331/10000000000000 : ℚ),(2006059833/2500000000000 : ℚ)⟩, ⟨(1087313951/1250000000000 : ℚ),(8698511609/10000000000000 : ℚ)⟩, ⟨(7796476893449/10000000000000 : ℚ),(155929537869/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(571678639/5000000000000 : ℚ),(1143357279/10000000000000 : ℚ)⟩, ⟨(198123577/10000000000000 : ℚ),(99061789/5000000000000 : ℚ)⟩, ⟨(4501650826883/5000000000000 : ℚ),(9003301653767/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-307513952239/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4475078290749/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(9838343776910963/33349770000000000000 : ℚ), (3488946292369/21282500000000000 : ℚ), (-147972247366037223/101230000000000000 : ℚ)]
            pairSlope := ![(-23285543319104/4071016845703125 : ℚ), (-8675920784429/1064125000000000 : ℚ), (30323491417098/12357177734375 : ℚ)]
            pairLower := ![(-797/11168 : ℚ), (-5/68 : ℚ), (321/352 : ℚ)]
            pairUpper := ![(3125/90112 : ℚ), (99/5464 : ℚ), (17729/18432 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21965282301/10000000000000 : ℚ),(10982641151/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203412649579/10000000000000 : ℚ),(10170632479/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3515993177/5000000000000 : ℚ),(1406397271/2000000000000 : ℚ)⟩, ⟨(7634278551/10000000000000 : ℚ),(954284819/1250000000000 : ℚ)⟩, ⟨(3880310856757/5000000000000 : ℚ),(1552124342703/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(483231609/5000000000000 : ℚ),(966463219/10000000000000 : ℚ)⟩, ⟨(162122161/10000000000000 : ℚ),(81061081/5000000000000 : ℚ)⟩, ⟨(4492906642961/5000000000000 : ℚ),(8985813285923/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-1088654657379/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (2902396518801/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(93205611002541/260468750000000000 : ℚ), (15992779075687/85130000000000000 : ℚ), (-774992039579/484375000000 : ℚ)]
            pairSlope := ![(-7888801182999/4069824218750000 : ℚ), (-98698005427941/10641250000000000 : ℚ), (1259367039579/484375000000 : ℚ)]
            pairLower := ![(-1309/22336 : ℚ), (-5/68 : ℚ), (673/704 : ℚ)]
            pairUpper := ![(267/5632 : ℚ), (99/5464 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32019254627/10000000000000 : ℚ),(8004813657/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268740418407/10000000000000 : ℚ),(33592552301/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4714356959/10000000000000 : ℚ),(29464731/62500000000 : ℚ)⟩, ⟨(1087313951/1250000000000 : ℚ),(8698511609/10000000000000 : ℚ)⟩, ⟨(8855120873109/10000000000000 : ℚ),(885512087311/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1329723259/5000000000000 : ℚ),(2659446519/10000000000000 : ℚ)⟩, ⟨(198123577/10000000000000 : ℚ),(99061789/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-403035373591/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5315689209281/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(644233048071133/2083750000000000000 : ℚ), (3488946292369/21282500000000000 : ℚ), (-7968998750373/4843750000000 : ℚ)]
            pairSlope := ![(-3469484782907/2034912109375000 : ℚ), (-8675920784429/1064125000000000 : ℚ), (12812748750373/4843750000000 : ℚ)]
            pairLower := ![(-1309/22336 : ℚ), (-5/68 : ℚ), (673/704 : ℚ)]
            pairUpper := ![(267/5632 : ℚ), (99/5464 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28788240969/10000000000000 : ℚ),(2878824097/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48324447357/2000000000000 : ℚ),(120811118393/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2045451469/5000000000000 : ℚ),(4090902939/10000000000000 : ℚ)⟩, ⟨(7634278551/10000000000000 : ℚ),(954284819/1250000000000 : ℚ)⟩, ⟨(552200291191/625000000000 : ℚ),(8835204659057/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(142713057/625000000000 : ℚ),(2283408913/10000000000000 : ℚ)⟩, ⟨(162122161/10000000000000 : ℚ),(81061081/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (121/128 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3758491516583/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (31662500576013/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-85178496137953/592430000000000000 : ℚ), (-26495711866597/54242500000000000 : ℚ), (-826827156217/541992187500 : ℚ)]
          pairSlope := ![(66324543252777/2314179687500000 : ℚ), (380415597102159/13560625000000000 : ℚ), (1368819343717/541992187500 : ℚ)]
          pairLower := ![(89/17664 : ℚ), (99/5464 : ℚ), (6613/7168 : ℚ)]
          pairUpper := ![(7/58 : ℚ), (19/172 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110543868133/10000000000000 : ℚ),(55271934067/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(586342603259/10000000000000 : ℚ),(29317130163/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6254787/10000000000000 : ℚ),(1563697/2500000000000 : ℚ)⟩, ⟨(198123577/10000000000000 : ℚ),(99061789/5000000000000 : ℚ)⟩, ⟨(8044543794689/10000000000000 : ℚ),(804454379469/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1423743824311/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (11867064203929/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-76683668868973/592430000000000000 : ℚ), (-95326594537429/216970000000000000 : ℚ), (-4247360690407/2709960937500 : ℚ)]
          pairSlope := ![(29835945715599/1157089843750000 : ℚ), (681924855110831/27121250000000000 : ℚ), (6957321627907/2709960937500 : ℚ)]
          pairLower := ![(89/17664 : ℚ), (99/5464 : ℚ), (6613/7168 : ℚ)]
          pairUpper := ![(7/58 : ℚ), (19/172 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101695987449/10000000000000 : ℚ),(2033919749/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(539412009269/10000000000000 : ℚ),(53941200927/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2400477/5000000000000 : ℚ),(960191/2000000000000 : ℚ)⟩, ⟨(162122161/10000000000000 : ℚ),(81061081/5000000000000 : ℚ)⟩, ⟨(8012193820597/10000000000000 : ℚ),(4006096910299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-3234658815109/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (28807312460769/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11259285314973/311890000000000000 : ℚ), (-68147547537551/172700000000000000 : ℚ), (-17929224979138719/12295000000000000 : ℚ)]
            pairSlope := ![(26705595894917/1218320312500000 : ℚ), (562039155690621/21587500000000000 : ℚ), (11778934795661/4802734375000 : ℚ)]
            pairLower := ![(73/44288 : ℚ), (43/2744 : ℚ), (51991/56320 : ℚ)]
            pairUpper := ![(1099/10496 : ℚ), (59/552 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23784255993/2500000000000 : ℚ),(95137023973/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(533468749273/10000000000000 : ℚ),(266734374637/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61239/2000000000000 : ℚ),(76549/2500000000000 : ℚ)⟩, ⟨(13388371/1000000000000 : ℚ),(133883711/10000000000000 : ℚ)⟩, ⟨(1007226003827/1250000000000 : ℚ),(8057808030617/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(22590687609/10000000000000 : ℚ),(2259068761/1000000000000 : ℚ)⟩, ⟨(23881682573/10000000000000 : ℚ),(11940841287/5000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1221911146467/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (10766974715343/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2011915143257/62378000000000000 : ℚ), (-61160847946157/172700000000000000 : ℚ), (-36808856368023531/24590000000000000 : ℚ)]
            pairSlope := ![(596406102587/30458007812500 : ℚ), (502847479092777/21587500000000000 : ℚ), (11963286245867/4802734375000 : ℚ)]
            pairLower := ![(73/44288 : ℚ), (43/2744 : ℚ), (51991/56320 : ℚ)]
            pairUpper := ![(1099/10496 : ℚ), (59/552 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87279367603/10000000000000 : ℚ),(21819841901/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244703970803/5000000000000 : ℚ),(489407941607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111127/5000000000000 : ℚ),(44451/2000000000000 : ℚ)⟩, ⟨(21752639/2000000000000 : ℚ),(27190799/2500000000000 : ℚ)⟩, ⟨(8025649567843/10000000000000 : ℚ),(2006412391961/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(10090162207/5000000000000 : ℚ),(4036064883/2000000000000 : ℚ)⟩, ⟨(10677770263/5000000000000 : ℚ),(21355540527/10000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3733469147699/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (31529613742731/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-56671885278411/155746250000000000 : ℚ), (-68147547537551/172700000000000000 : ℚ), (-3408646601203/2113769531250 : ℚ)]
            pairSlope := ![(35000051445473/1216767578125000 : ℚ), (562039155690621/21587500000000000 : ℚ), (5522416132453/2113769531250 : ℚ)]
            pairLower := ![(1145/88576 : ℚ), (43/2744 : ℚ), (108311/112640 : ℚ)]
            pairUpper := ![(19/164 : ℚ), (59/552 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109807916107/10000000000000 : ℚ),(27451979027/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72985216997/1250000000000 : ℚ),(583881735977/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15923973/2000000000000 : ℚ),(39809933/5000000000000 : ℚ)⟩, ⟨(13388371/1000000000000 : ℚ),(133883711/10000000000000 : ℚ)⟩, ⟨(8995924339553/10000000000000 : ℚ),(4497962169777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(29686317831/10000000000000 : ℚ),(3710789729/1250000000000 : ℚ)⟩, ⟨(23881682573/10000000000000 : ℚ),(11940841287/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-282818047083/16000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (2363159336571/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-244857732510473/747582000000000000 : ℚ), (-61160847946157/172700000000000000 : ℚ), (-46740045733/28183593750 : ℚ)]
            pairSlope := ![(11787364530916/456287841796875 : ℚ), (502847479092777/21587500000000000 : ℚ), (74923639483/28183593750 : ℚ)]
            pairLower := ![(1145/88576 : ℚ), (43/2744 : ℚ), (108311/112640 : ℚ)]
            pairUpper := ![(19/164 : ℚ), (59/552 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20201289077/2000000000000 : ℚ),(50503222693/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268540833701/5000000000000 : ℚ),(537081667403/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16015331/2500000000000 : ℚ),(2562453/400000000000 : ℚ)⟩, ⟨(21752639/2000000000000 : ℚ),(27190799/2500000000000 : ℚ)⟩, ⟨(8978314007049/10000000000000 : ℚ),(179566280141/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(6663337779/2500000000000 : ℚ),(26653351117/10000000000000 : ℚ)⟩, ⟨(10677770263/5000000000000 : ℚ),(21355540527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (121/128 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3723605595821/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (31477140578421/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-214391561467127/459686000000000000 : ℚ), (-2115924045649/12445000000000000 : ℚ), (-8753583467301/5781250000000 : ℚ)]
          pairSlope := ![(314372265241441/8978242187500000 : ℚ), (1684185222239/77781250000000 : ℚ), (14534833467301/5781250000000 : ℚ)]
          pairLower := ![(2423/178432 : ℚ), (43/5408 : ℚ), (411/448 : ℚ)]
          pairUpper := ![(23/176 : ℚ), (1/10 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2737945291/250000000000 : ℚ),(109517811641/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(582910010711/10000000000000 : ℚ),(72863751339/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(90944787/10000000000000 : ℚ),(22736197/2500000000000 : ℚ)⟩, ⟨(21437087/10000000000000 : ℚ),(669909/312500000000 : ℚ)⟩, ⟨(1980898804739/2500000000000 : ℚ),(7923595218957/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4109424011/1000000000000 : ℚ),(41094240111/10000000000000 : ℚ)⟩, ⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1410285222063/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (11795554371249/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-51079337238967/120970000000000000 : ℚ), (-3777781587603/24890000000000000 : ℚ), (-121515188657/78125000000 : ℚ)]
          pairSlope := ![(14948736079123/472539062500000 : ℚ), (1501223628281/77781250000000 : ℚ), (199640188657/78125000000 : ℚ)]
          pairLower := ![(2423/178432 : ℚ), (43/5408 : ℚ), (411/448 : ℚ)]
          pairUpper := ![(23/176 : ℚ), (1/10 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100734658717/10000000000000 : ℚ),(50367329359/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(536161562329/10000000000000 : ℚ),(53616156233/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(73353669/10000000000000 : ℚ),(7335367/1000000000000 : ℚ)⟩, ⟨(8417001/5000000000000 : ℚ),(16834003/10000000000000 : ℚ)⟩, ⟨(12623228809/16000000000 : ℚ),(3944759002813/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(927965267/250000000000 : ℚ),(37118610681/10000000000000 : ℚ)⟩, ⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-3193442049263/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (28575646133211/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3864447768215443/16347330000000000000 : ℚ), (-240620691707/1685830000000000 : ℚ), (-84977097830576561/58817500000000000 : ℚ)]
            pairSlope := ![(21259633575433/798209472656250 : ℚ), (217571530922579/10536437500000000 : ℚ), (11204668018269/4595117187500 : ℚ)]
            pairLower := ![(803/89344 : ℚ), (19/2720 : ℚ), (12933/14080 : ℚ)]
            pairUpper := ![(5089/45056 : ℚ), (267/2732 : ℚ), (8893/9216 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93924766153/10000000000000 : ℚ),(46962383077/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16536832253/312500000000 : ℚ),(529178632097/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1865243/625000000000 : ℚ),(29843889/10000000000000 : ℚ)⟩, ⟨(1511119/1000000000000 : ℚ),(15111191/10000000000000 : ℚ)⟩, ⟨(7949885642667/10000000000000 : ℚ),(1987471410667/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(27718869123/10000000000000 : ℚ),(6929717281/2500000000000 : ℚ)⟩, ⟨(18753508479/10000000000000 : ℚ),(29302357/15625000000 : ℚ)⟩, ⟨(9081670290977/10000000000000 : ℚ),(4540835145489/5000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1206054821773/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (10677851367337/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3470874845322067/16347330000000000000 : ℚ), (-214509271222867/1685830000000000000 : ℚ), (-34885797814404483/23527000000000000 : ℚ)]
            pairSlope := ![(9532908183887/399104736328125 : ℚ), (19370769714731/1053643750000000 : ℚ), (28445264245233/11487792968750 : ℚ)]
            pairLower := ![(803/89344 : ℚ), (19/2720 : ℚ), (12933/14080 : ℚ)]
            pairUpper := ![(5089/45056 : ℚ), (267/2732 : ℚ), (8893/9216 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43073386491/5000000000000 : ℚ),(86146772983/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485356880333/10000000000000 : ℚ),(242678440167/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(147373/62500000000 : ℚ),(23579681/10000000000000 : ℚ)⟩, ⟨(147373/125000000000 : ℚ),(11789841/10000000000000 : ℚ)⟩, ⟨(7916180945501/10000000000000 : ℚ),(3958090472751/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2485532801/1000000000000 : ℚ),(24855328011/10000000000000 : ℚ)⟩, ⟨(333898181/200000000000 : ℚ),(16694909051/10000000000000 : ℚ)⟩, ⟨(9065484551369/10000000000000 : ℚ),(906548455137/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-743678073019/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (31449375239229/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1407622614395161/2041330000000000000 : ℚ), (-240620691707/1685830000000000 : ℚ), (-3600980284709/2240234375000 : ℚ)]
            pairSlope := ![(137745173841583/3986972656250000 : ℚ), (217571530922579/10536437500000000 : ℚ), (5841214659709/2240234375000 : ℚ)]
            pairLower := ![(3715/178688 : ℚ), (19/2720 : ℚ), (27013/28160 : ℚ)]
            pairUpper := ![(351/2816 : ℚ), (267/2732 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109364422501/10000000000000 : ℚ),(54682211251/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(582395837763/10000000000000 : ℚ),(145598959441/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(287230967/10000000000000 : ℚ),(35903871/1250000000000 : ℚ)⟩, ⟨(1511119/1000000000000 : ℚ),(15111191/10000000000000 : ℚ)⟩, ⟨(8937960970961/10000000000000 : ℚ),(4468980485481/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4520964233/1250000000000 : ℚ),(7233542773/2000000000000 : ℚ)⟩, ⟨(18753508479/10000000000000 : ℚ),(29302357/15625000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1408273443847/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (11784843875849/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-159233975496747/255166250000000000 : ℚ), (-214509271222867/1685830000000000000 : ℚ), (-925771445339/560058593750 : ℚ)]
            pairSlope := ![(7763147265577/249185791015625 : ℚ), (19370769714731/1053643750000000 : ℚ), (1485830039089/560058593750 : ℚ)]
            pairLower := ![(3715/178688 : ℚ), (19/2720 : ℚ), (27013/28160 : ℚ)]
            pairUpper := ![(351/2816 : ℚ), (267/2732 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100590960273/10000000000000 : ℚ),(50295480137/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(535674721629/10000000000000 : ℚ),(53567472163/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236659767/10000000000000 : ℚ),(29582471/1250000000000 : ℚ)⟩, ⟨(147373/125000000000 : ℚ),(11789841/10000000000000 : ℚ)⟩, ⟨(8919396335207/10000000000000 : ℚ),(1114924541901/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(6518306491/2000000000000 : ℚ),(4073941557/1250000000000 : ℚ)⟩, ⟨(333898181/200000000000 : ℚ),(16694909051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (7/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (7/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-429186705117/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (8076121199379/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(283123647918133/823930000000000000 : ℚ), (30889624275733/118770000000000000 : ℚ), (-1387983298319607/1167500000000000 : ℚ)]
        pairSlope := ![(-4084360547201/201154785156250 : ℚ), (-1661968778831/185578125000000 : ℚ), (788695405101/364843750000 : ℚ)]
        pairLower := ![(-51/464 : ℚ), (-13/172 : ℚ), (119/144 : ℚ)]
        pairUpper := ![(365/22528 : ℚ), (67/2768 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(788946149/625000000000 : ℚ),(2524627677/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37389449997/2500000000000 : ℚ),(149557799989/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6438444207/2500000000000 : ℚ),(25753776829/10000000000000 : ℚ)⟩, ⟨(585598913/625000000000 : ℚ),(9369582609/10000000000000 : ℚ)⟩, ⟨(1195165540143/2000000000000 : ℚ),(1493956925179/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(14650067/1000000000000 : ℚ),(146500671/10000000000000 : ℚ)⟩, ⟨(54133181/1250000000000 : ℚ),(433065449/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-156175639449/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (2907700442823/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(252669680905689/823930000000000000 : ℚ), (6739558650619/29692500000000000 : ℚ), (-709741693620089/583750000000000 : ℚ)]
        pairSlope := ![(-1829672857529/100577392578125 : ℚ), (-58582346392079/7423125000000000 : ℚ), (19952592347727/9121093750000 : ℚ)]
        pairLower := ![(-51/464 : ℚ), (-13/172 : ℚ), (119/144 : ℚ)]
        pairUpper := ![(365/22528 : ℚ), (67/2768 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174303169/156250000000 : ℚ),(11155402817/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66084100973/5000000000000 : ℚ),(132168201947/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(45042613/19531250000 : ℚ),(23061817857/10000000000000 : ℚ)⟩, ⟨(1646914243/2000000000000 : ℚ),(514660701/625000000000 : ℚ)⟩, ⟨(1183824397787/2000000000000 : ℚ),(739890248617/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(29802873/2500000000000 : ℚ),(119211493/10000000000000 : ℚ)⟩, ⟨(179770727/5000000000000 : ℚ),(71908291/2000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-2243994561013/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (22883020662951/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(34638496866497/80122000000000000 : ℚ), (-1639676197693/14615625000000000 : ℚ), (-332111105930353/271250000000000 : ℚ)]
        pairSlope := ![(689529632143/48902587890625 : ℚ), (5064965588501/228369140625000 : ℚ), (149269758399/67812500000 : ℚ)]
        pairLower := ![(-99/3712 : ℚ), (7/1376 : ℚ), (967/1152 : ℚ)]
        pairUpper := ![(1081/11264 : ℚ), (143/1384 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16499960007/2500000000000 : ℚ),(65999840029/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211879820953/5000000000000 : ℚ),(423759641907/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(70336949/1250000000000 : ℚ),(562695593/10000000000000 : ℚ)⟩, ⟨(6419407/10000000000000 : ℚ),(401213/625000000000 : ℚ)⟩, ⟨(6233468748577/10000000000000 : ℚ),(3116734374289/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1115935923/625000000000 : ℚ),(17854974769/10000000000000 : ℚ)⟩, ⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-841961209037/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (8495001076749/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(153067762133693/400610000000000000 : ℚ), (-7813254885613/77950000000000000 : ℚ), (-388376596621301/310000000000000 : ℚ)]
        pairSlope := ![(4916150017339/391220703125000 : ℚ), (24115879705551/1217968750000000 : ℚ), (168671510487/75683593750 : ℚ)]
        pairLower := ![(-99/3712 : ℚ), (7/1376 : ℚ), (967/1152 : ℚ)]
        pairUpper := ![(1081/11264 : ℚ), (143/1384 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30070043179/5000000000000 : ℚ),(60140086359/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(386136412579/10000000000000 : ℚ),(19306820629/500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(11735859/250000000000 : ℚ),(469434361/10000000000000 : ℚ)⟩, ⟨(2464841/5000000000000 : ℚ),(4929683/10000000000000 : ℚ)⟩, ⟨(308957320953/500000000000 : ℚ),(6179146419061/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(15880562941/10000000000000 : ℚ),(7940281471/5000000000000 : ℚ)⟩, ⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-5/32 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-739326306063/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (11374046156817/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17000872996261507/64319690000000000000 : ℚ), (91140319647569/433727500000000000 : ℚ), (-878669093317801/610000000000000 : ℚ)]
            pairSlope := ![(-1423564171647829/125624394531250000 : ℚ), (-747329843202423/108431875000000000 : ℚ), (2029745597409/833984375000 : ℚ)]
            pairLower := ![(-921/11104 : ℚ), (-46/689 : ℚ), (1057/1152 : ℚ)]
            pairUpper := ![(3715/178688 : ℚ), (67/2768 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21744891353/10000000000000 : ℚ),(10872445677/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42126096877/2000000000000 : ℚ),(105315242193/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1204221781/1000000000000 : ℚ),(12042217811/10000000000000 : ℚ)⟩, ⟨(6702768907/10000000000000 : ℚ),(1675692227/2500000000000 : ℚ)⟩, ⟨(3963243687149/5000000000000 : ℚ),(7926487374299/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(287230967/10000000000000 : ℚ),(35903871/1250000000000 : ℚ)⟩, ⟨(54133181/1250000000000 : ℚ),(433065449/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-271754709153/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (827305104153/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(7461918268260991/32159845000000000000 : ℚ), (158017802669987/867455000000000000 : ℚ), (-225438483167323/152500000000000 : ℚ)]
            pairSlope := ![(-629498686079997/62812197265625000 : ℚ), (-654968701303111/108431875000000000 : ℚ), (1472178456279/595703125000 : ℚ)]
            pairLower := ![(-921/11104 : ℚ), (-46/689 : ℚ), (1057/1152 : ℚ)]
            pairUpper := ![(3715/178688 : ℚ), (67/2768 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4852762663/2500000000000 : ℚ),(19411050653/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188023887307/10000000000000 : ℚ),(47005971827/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2126549433/2000000000000 : ℚ),(5316373583/5000000000000 : ℚ)⟩, ⟨(5854383617/10000000000000 : ℚ),(2927191809/5000000000000 : ℚ)⟩, ⟨(7892451060603/10000000000000 : ℚ),(1973112765151/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(236659767/10000000000000 : ℚ),(29582471/1250000000000 : ℚ)⟩, ⟨(179770727/5000000000000 : ℚ),(71908291/2000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-191225259851/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (13373080528599/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2532231671511749/8029890000000000000 : ℚ), (91140319647569/433727500000000000 : ℚ), (-2980410433097/1855468750000 : ℚ)]
            pairSlope := ![(-841682950591321/125467031250000000 : ℚ), (-747329843202423/108431875000000000 : ℚ), (4835879183097/1855468750000 : ℚ)]
            pairLower := ![(-1577/22208 : ℚ), (-46/689 : ℚ), (2209/2304 : ℚ)]
            pairUpper := ![(91/2792 : ℚ), (67/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28121361741/10000000000000 : ℚ),(14060680871/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123824819709/5000000000000 : ℚ),(247649639419/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7917171639/10000000000000 : ℚ),(197929291/250000000000 : ℚ)⟩, ⟨(6702768907/10000000000000 : ℚ),(1675692227/2500000000000 : ℚ)⟩, ⟨(8925360181533/10000000000000 : ℚ),(4462680090767/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(30219701/312500000000 : ℚ),(967030433/10000000000000 : ℚ)⟩, ⟨(54133181/1250000000000 : ℚ),(433065449/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-353121625581/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (4886752154999/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(10003384947487/36499500000000000 : ℚ), (158017802669987/867455000000000000 : ℚ), (-3064880649659/1855468750000 : ℚ)]
            pairSlope := ![(-6739434145393/1140609375000000 : ℚ), (-654968701303111/108431875000000000 : ℚ), (4920349399659/1855468750000 : ℚ)]
            pairLower := ![(-1577/22208 : ℚ), (-46/689 : ℚ), (2209/2304 : ℚ)]
            pairUpper := ![(91/2792 : ℚ), (67/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12611486627/5000000000000 : ℚ),(5044594651/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111062548977/5000000000000 : ℚ),(44425019591/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6936432629/10000000000000 : ℚ),(693643263/1000000000000 : ℚ)⟩, ⟨(5854383617/10000000000000 : ℚ),(2927191809/5000000000000 : ℚ)⟩, ⟨(8906589022297/10000000000000 : ℚ),(4453294511149/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(814885219/10000000000000 : ℚ),(40744261/500000000000 : ℚ)⟩, ⟨(179770727/5000000000000 : ℚ),(71908291/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-634864543883/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (10333841212899/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(235304954375843/1063313000000000000 : ℚ), (40835825033949/215432500000000000 : ℚ), (-133368522083899/92500000000000 : ℚ)]
            pairSlope := ![(-67790441199111/5191958007812500 : ℚ), (-85965547176533/10771625000000000 : ℚ), (219978893003/90332031250 : ℚ)]
            pairLower := ![(-241/2784 : ℚ), (-12/173 : ℚ), (6229/6784 : ℚ)]
            pairUpper := ![(1895/119296 : ℚ), (113/5552 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18672486583/10000000000000 : ℚ),(2334060823/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47841857467/2500000000000 : ℚ),(191367429869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13515717053/10000000000000 : ℚ),(6757858527/5000000000000 : ℚ)⟩, ⟨(7431301571/10000000000000 : ℚ),(1857825393/2500000000000 : ℚ)⟩, ⟨(1588355543367/2000000000000 : ℚ),(1985444429209/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(138884889/10000000000000 : ℚ),(13888489/1000000000000 : ℚ)⟩, ⟨(67801339/2500000000000 : ℚ),(271205357/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-232700275987/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (149905443259/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2073110438136929/10633130000000000000 : ℚ), (142001149458189/861730000000000000 : ℚ), (-36682452067604947/24790000000000000 : ℚ)]
            pairSlope := ![(-48027744673053/4153566406250000 : ℚ), (-11780895913001/1683066406250000 : ℚ), (29932300854069/12104492187500 : ℚ)]
            pairLower := ![(-241/2784 : ℚ), (-12/173 : ℚ), (6229/6784 : ℚ)]
            pairUpper := ![(1895/119296 : ℚ), (113/5552 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16621448283/10000000000000 : ℚ),(4155362071/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42586773653/2500000000000 : ℚ),(170347094613/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(186864373/156250000000 : ℚ),(11959319873/10000000000000 : ℚ)⟩, ⟨(406444883/625000000000 : ℚ),(6503118129/10000000000000 : ℚ)⟩, ⟨(3953978980937/5000000000000 : ℚ),(12652732739/16000000000 : ℚ)⟩]
            upperPowers := ![⟨(112902657/10000000000000 : ℚ),(56451329/5000000000000 : ℚ)⟩, ⟨(13951141/625000000000 : ℚ),(223218257/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-827884837047/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (12213807286707/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(18239777311343/63170000000000000 : ℚ), (40835825033949/215432500000000000 : ℚ), (-11613242414727/7226562500000 : ℚ)]
            pairSlope := ![(-8241429065901/987031250000000 : ℚ), (-85965547176533/10771625000000000 : ℚ), (18839804914727/7226562500000 : ℚ)]
            pairLower := ![(-139/1856 : ℚ), (-12/173 : ℚ), (13013/13568 : ℚ)]
            pairUpper := ![(51/1864 : ℚ), (113/5552 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24349554029/10000000000000 : ℚ),(2434955403/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11309080821/500000000000 : ℚ),(226181616421/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9140699601/10000000000000 : ℚ),(4570349801/5000000000000 : ℚ)⟩, ⟨(7431301571/10000000000000 : ℚ),(1857825393/2500000000000 : ℚ)⟩, ⟨(4466797974111/5000000000000 : ℚ),(8933595948223/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12057729/200000000000 : ℚ),(602886451/10000000000000 : ℚ)⟩, ⟨(67801339/2500000000000 : ℚ),(271205357/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-304944449219/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (4451246750863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(13914769741617/55273750000000000 : ℚ), (142001149458189/861730000000000000 : ℚ), (-8956861661849/5419921875000 : ℚ)]
            pairSlope := ![(-50854055213867/6909218750000000 : ℚ), (-11780895913001/1683066406250000 : ℚ), (14376783536849/5419921875000 : ℚ)]
            pairLower := ![(-139/1856 : ℚ), (-12/173 : ℚ), (13013/13568 : ℚ)]
            pairUpper := ![(51/1864 : ℚ), (113/5552 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21781746371/10000000000000 : ℚ),(5445436593/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101164698883/5000000000000 : ℚ),(202329397767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4014868103/5000000000000 : ℚ),(8029736207/10000000000000 : ℚ)⟩, ⟨(406444883/625000000000 : ℚ),(6503118129/10000000000000 : ℚ)⟩, ⟨(8914959733067/10000000000000 : ℚ),(2228739933267/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(20144279/400000000000 : ℚ),(7868859/156250000000 : ℚ)⟩, ⟨(13951141/625000000000 : ℚ),(223218257/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-724427830933/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (2245837896747/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3419644750369241/11005570000000000000 : ℚ), (11849495699083/70565000000000000 : ℚ), (-17076235668589551/11959250000000000 : ℚ)]
            pairSlope := ![(-22919790847679/2686906738281250 : ℚ), (-173968727223123/17641250000000000 : ℚ), (11307804644277/4671582031250 : ℚ)]
            pairLower := ![(-569/7456 : ℚ), (-17/228 : ℚ), (263/288 : ℚ)]
            pairUpper := ![(1285/45056 : ℚ), (43/2744 : ℚ), (104437/108544 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5326675227/2500000000000 : ℚ),(21306700909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103973976701/5000000000000 : ℚ),(207947953403/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(96169463/100000000000 : ℚ),(9616946301/10000000000000 : ℚ)⟩, ⟨(9032084683/10000000000000 : ℚ),(2258021171/2500000000000 : ℚ)⟩, ⟨(7825656913479/10000000000000 : ℚ),(195641422837/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(674382567/10000000000000 : ℚ),(84297821/1250000000000 : ℚ)⟩, ⟨(13388371/1000000000000 : ℚ),(133883711/10000000000000 : ℚ)⟩, ⟨(9010961383529/10000000000000 : ℚ),(901096138353/1000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-266178101529/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4082304627049/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(186502104556361/687848125000000000 : ℚ), (10355558061721/70565000000000000 : ℚ), (-350441131793376887/239185000000000000 : ℚ)]
            pairSlope := ![(-10113020648368/1343453369140625 : ℚ), (-76481586167847/8820625000000000 : ℚ), (287009307410049/116789550781250 : ℚ)]
            pairLower := ![(-569/7456 : ℚ), (-17/228 : ℚ), (263/288 : ℚ)]
            pairUpper := ![(1285/45056 : ℚ), (43/2744 : ℚ), (104437/108544 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148536887/78125000000 : ℚ),(19012721537/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185559301229/10000000000000 : ℚ),(18555930123/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8456049359/10000000000000 : ℚ),(105700617/125000000000 : ℚ)⟩, ⟨(7932566189/10000000000000 : ℚ),(793256619/1000000000000 : ℚ)⟩, ⟨(7790206447289/10000000000000 : ℚ),(779020644729/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(564499887/10000000000000 : ℚ),(35281243/625000000000 : ℚ)⟩, ⟨(21752639/2000000000000 : ℚ),(27190799/2500000000000 : ℚ)⟩, ⟨(8993599769763/10000000000000 : ℚ),(2248399942441/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-950261229487/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (2664274237983/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(9366185494397/27490800000000000 : ℚ), (11849495699083/70565000000000000 : ℚ), (-6255479382653/3906250000000 : ℚ)]
            pairSlope := ![(-2142105849521/536929687500000 : ℚ), (-173968727223123/17641250000000000 : ℚ), (10161729382653/3906250000000 : ℚ)]
            pairLower := ![(-953/14912 : ℚ), (-17/228 : ℚ), (551/576 : ℚ)]
            pairUpper := ![(115/2816 : ℚ), (43/2744 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27948859689/10000000000000 : ℚ),(2794885969/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3854563423/156250000000 : ℚ),(246692059073/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2978337567/5000000000000 : ℚ),(1191335027/2000000000000 : ℚ)⟩, ⟨(9032084683/10000000000000 : ℚ),(2258021171/2500000000000 : ℚ)⟩, ⟨(4435459478741/5000000000000 : ℚ),(8870918957483/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1777771799/10000000000000 : ℚ),(8888859/50000000000 : ℚ)⟩, ⟨(13388371/1000000000000 : ℚ),(133883711/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-350915519231/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (38938416297/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(202632103483009/687270000000000000 : ℚ), (10355558061721/70565000000000000 : ℚ), (-6432415617413/3906250000000 : ℚ)]
            pairSlope := ![(-1177797608647/335581054687500 : ℚ), (-76481586167847/8820625000000000 : ℚ), (10338665617413/3906250000000 : ℚ)]
            pairLower := ![(-953/14912 : ℚ), (-17/228 : ℚ), (551/576 : ℚ)]
            pairUpper := ![(115/2816 : ℚ), (43/2744 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25065394229/10000000000000 : ℚ),(2506539423/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221241001687/10000000000000 : ℚ),(27655125211/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2595683699/5000000000000 : ℚ),(5191367399/10000000000000 : ℚ)⟩, ⟨(7932566189/10000000000000 : ℚ),(793256619/1000000000000 : ℚ)⟩, ⟨(4425629687921/5000000000000 : ℚ),(8851259375843/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(757529023/5000000000000 : ℚ),(1515058047/10000000000000 : ℚ)⟩, ⟨(21752639/2000000000000 : ℚ),(27190799/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-623780150741/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (10219871099961/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(140169180323/513000000000000 : ℚ), (30933872687791/210530000000000000 : ℚ), (-968858557530220309/676930000000000000 : ℚ)]
            pairSlope := ![(-17349100681/1628173828125 : ℚ), (-275074224966073/26316250000000000 : ℚ), (801244568615179/330532226562500 : ℚ)]
            pairLower := ![(-13/160 : ℚ), (-13/172 : ℚ), (1551/1696 : ℚ)]
            pairUpper := ![(2015/90112 : ℚ), (73/5512 : ℚ), (25625/26624 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(917323751/500000000000 : ℚ),(18346475021/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189256872221/10000000000000 : ℚ),(94628436111/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11389983581/10000000000000 : ℚ),(5694991791/5000000000000 : ℚ)⟩, ⟨(585598913/625000000000 : ℚ),(9369582609/10000000000000 : ℚ)⟩, ⟨(157120213427/200000000000 : ℚ),(7856010671351/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5463231/156250000000 : ℚ),(69929357/2000000000000 : ℚ)⟩, ⟨(85003509/10000000000000 : ℚ),(8500351/1000000000000 : ℚ)⟩, ⟨(9018920059761/10000000000000 : ℚ),(4509460029881/5000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-9142515593/3200000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (3705095341761/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2150059712779/8977500000000000 : ℚ), (3384374468297/26316250000000000 : ℚ), (-198839230730914831/135386000000000000 : ℚ)]
            pairSlope := ![(-107330856578/11397216796875 : ℚ), (-60484226718799/6579062500000000 : ℚ), (16270141234269/6610644531250 : ℚ)]
            pairLower := ![(-13/160 : ℚ), (-13/172 : ℚ), (1551/1696 : ℚ)]
            pairUpper := ![(2015/90112 : ℚ), (73/5512 : ℚ), (25625/26624 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163259207/100000000000 : ℚ),(16325920701/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1347307397/80000000000 : ℚ),(84206712313/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10046487923/10000000000000 : ℚ),(2511621981/2500000000000 : ℚ)⟩, ⟨(1646914243/2000000000000 : ℚ),(514660701/625000000000 : ℚ)⟩, ⟨(977622920733/1250000000000 : ℚ),(1564196673173/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11565493/400000000000 : ℚ),(144568663/5000000000000 : ℚ)⟩, ⟨(68475867/10000000000000 : ℚ),(17118967/2500000000000 : ℚ)⟩, ⟨(4500845138457/5000000000000 : ℚ),(1800338055383/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-164700193103/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (12173045725773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2598928487877/8158000000000000 : ℚ), (30933872687791/210530000000000000 : ℚ), (-3631515682013/2265625000000 : ℚ)]
            pairSlope := ![(-483229583683/79667968750000 : ℚ), (-275074224966073/26316250000000000 : ℚ), (5897140682013/2265625000000 : ℚ)]
            pairLower := ![(-31/448 : ℚ), (-13/172 : ℚ), (3247/3392 : ℚ)]
            pairUpper := ![(193/5632 : ℚ), (73/5512 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24220616631/10000000000000 : ℚ),(3027577079/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225426772699/10000000000000 : ℚ),(2254267727/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3691441071/5000000000000 : ℚ),(7382882143/10000000000000 : ℚ)⟩, ⟨(585598913/625000000000 : ℚ),(9369582609/10000000000000 : ℚ)⟩, ⟨(8887331946789/10000000000000 : ℚ),(888733194679/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1107173263/10000000000000 : ℚ),(69198329/625000000000 : ℚ)⟩, ⟨(85003509/10000000000000 : ℚ),(8500351/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-303299864599/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (4435955282099/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2819741340471/10197500000000000 : ℚ), (3384374468297/26316250000000000 : ℚ), (-37342953999089/22656250000000 : ℚ)]
            pairSlope := ![(-53174699501/9958496093750 : ℚ), (-60484226718799/6579062500000000 : ℚ), (59999203999089/22656250000000 : ℚ)]
            pairLower := ![(-31/448 : ℚ), (-13/172 : ℚ), (3247/3392 : ℚ)]
            pairUpper := ![(193/5632 : ℚ), (73/5512 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21664276041/10000000000000 : ℚ),(10832138021/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50408582751/2500000000000 : ℚ),(40326866201/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6459964323/10000000000000 : ℚ),(1614991081/2500000000000 : ℚ)⟩, ⟨(1646914243/2000000000000 : ℚ),(514660701/625000000000 : ℚ)⟩, ⟨(4433969773593/5000000000000 : ℚ),(8867939547187/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(935320219/10000000000000 : ℚ),(46766011/500000000000 : ℚ)⟩, ⟨(68475867/10000000000000 : ℚ),(17118967/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2985252661063/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (27388093211307/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(10718342172229/315939400000000000 : ℚ), (-133431565108307/429490000000000000 : ℚ), (-362136492163359/248125000000000 : ℚ)]
            pairSlope := ![(30355269499581/1542672851562500 : ℚ), (1293832334411721/53686250000000000 : ℚ), (1189172490867/484619140625 : ℚ)]
            pairLower := ![(-153/88832 : ℚ), (73/5512 : ℚ), (8513/9216 : ℚ)]
            pairUpper := ![(8951/89344 : ℚ), (143/1384 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87801548853/10000000000000 : ℚ),(43900774427/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12679672783/250000000000 : ℚ),(507186911321/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(344769/10000000000000 : ℚ),(34477/1000000000000 : ℚ)⟩, ⟨(85003509/10000000000000 : ℚ),(8500351/1000000000000 : ℚ)⟩, ⟨(8071578070663/10000000000000 : ℚ),(1008947258833/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(20052874929/10000000000000 : ℚ),(2005287493/1000000000000 : ℚ)⟩, ⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-225204422819/16000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (10221330361033/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(477593214259831/15796970000000000000 : ℚ), (-238961007469737/858980000000000000 : ℚ), (-5947846746554823/3970000000000000 : ℚ)]
            pairSlope := ![(541135180943627/30853457031250000 : ℚ), (2310914943589993/107372500000000000 : ℚ), (96624196983/38769531250 : ℚ)]
            pairLower := ![(-153/88832 : ℚ), (73/5512 : ℚ), (8513/9216 : ℚ)]
            pairUpper := ![(8951/89344 : ℚ), (143/1384 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16086030201/2000000000000 : ℚ),(40215075503/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(464605925501/10000000000000 : ℚ),(232302962751/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(62701/2500000000000 : ℚ),(50161/2000000000000 : ℚ)⟩, ⟨(68475867/10000000000000 : ℚ),(17118967/2500000000000 : ℚ)⟩, ⟨(200990471401/250000000000 : ℚ),(8039618856041/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(446845061/250000000000 : ℚ),(17873802441/10000000000000 : ℚ)⟩, ⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-689815727157/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (29995315065189/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-83671685643769/350382500000000000 : ℚ), (-133431565108307/429490000000000000 : ℚ), (-5537667928597/3432617187500 : ℚ)]
            pairSlope := ![(355694874489889/13686816406250000 : ℚ), (1293832334411721/53686250000000000 : ℚ), (8970285116097/3432617187500 : ℚ)]
            pairLower := ![(1655/177664 : ℚ), (73/5512 : ℚ), (17729/18432 : ℚ)]
            pairUpper := ![(155/1396 : ℚ), (143/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50721744643/5000000000000 : ℚ),(101443489287/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(555468797503/10000000000000 : ℚ),(8679199961/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(8218189/2500000000000 : ℚ),(32872757/10000000000000 : ℚ)⟩, ⟨(85003509/10000000000000 : ℚ),(8500351/1000000000000 : ℚ)⟩, ⟨(4501650826883/5000000000000 : ℚ),(9003301653767/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26467014523/10000000000000 : ℚ),(6616753631/2500000000000 : ℚ)⟩, ⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1304459020043/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (11224333823329/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45056965202467/210229500000000000 : ℚ), (-238961007469737/858980000000000000 : ℚ), (-5695063239193/3432617187500 : ℚ)]
            pairSlope := ![(956167792744321/41060449218750000 : ℚ), (2310914943589993/107372500000000000 : ℚ), (9127680426693/3432617187500 : ℚ)]
            pairLower := ![(1655/177664 : ℚ), (73/5512 : ℚ), (17729/18432 : ℚ)]
            pairUpper := ![(155/1396 : ℚ), (143/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93175644287/10000000000000 : ℚ),(727934721/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510196991969/10000000000000 : ℚ),(51019699197/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13009663/5000000000000 : ℚ),(26019327/10000000000000 : ℚ)⟩, ⟨(68475867/10000000000000 : ℚ),(17118967/2500000000000 : ℚ)⟩, ⟨(4492906642961/5000000000000 : ℚ),(8985813285923/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23712495947/10000000000000 : ℚ),(5928123987/2500000000000 : ℚ)⟩, ⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2748313723373/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (25998529392621/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(234711422988441/2614190000000000000 : ℚ), (-25219400325591/106790000000000000 : ℚ), (-105221672141319/72031250000000 : ℚ)]
            pairSlope := ![(89712140473497/5105839843750000 : ℚ), (29695721646503/1334875000000000 : ℚ), (6908131924446/2813720703125 : ℚ)]
            pairLower := ![(-113/22272 : ℚ), (15/1384 : ℚ), (50165/54272 : ℚ)]
            pairUpper := ![(5707/59648 : ℚ), (277/2776 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10104094571/1250000000000 : ℚ),(80832756569/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(481454248011/10000000000000 : ℚ),(120363562003/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(398329/625000000000 : ℚ),(1274653/2000000000000 : ℚ)⟩, ⟨(2473711/500000000000 : ℚ),(49474221/10000000000000 : ℚ)⟩, ⟨(8085883390511/10000000000000 : ℚ),(505367711907/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(4427232923/2500000000000 : ℚ),(17708931693/10000000000000 : ℚ)⟩, ⟨(991819937/500000000000 : ℚ),(19836398741/10000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1035063617571/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9687892745861/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(52133252418257/653547500000000000 : ℚ), (-22529874376887/106790000000000000 : ℚ), (-1382577869151699/922000000000000 : ℚ)]
            pairSlope := ![(79783516001829/5105839843750000 : ℚ), (264704281313831/13348750000000000 : ℚ), (7016467327894/2813720703125 : ℚ)]
            pairLower := ![(-113/22272 : ℚ), (15/1384 : ℚ), (50165/54272 : ℚ)]
            pairUpper := ![(5707/59648 : ℚ), (277/2776 : ℚ), (495/512 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73933115539/10000000000000 : ℚ),(3696655777/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17614350447/400000000000 : ℚ),(55044845147/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4893593/10000000000000 : ℚ),(2446797/5000000000000 : ℚ)⟩, ⟨(39457241/10000000000000 : ℚ),(19728621/5000000000000 : ℚ)⟩, ⟨(2013532909189/2500000000000 : ℚ),(8054131636757/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15748273989/10000000000000 : ℚ),(1574827399/1000000000000 : ℚ)⟩, ⟨(3535459289/2000000000000 : ℚ),(8838648223/5000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-127149095449/8000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (28492671813291/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-230938678380223/1738415000000000000 : ℚ), (-25219400325591/106790000000000000 : ℚ), (-3236533573541/2005371093750 : ℚ)]
            pairSlope := ![(79314516213039/3395341796875000 : ℚ), (29695721646503/1334875000000000 : ℚ), (5241904667291/2005371093750 : ℚ)]
            pairLower := ![(85/14848 : ℚ), (15/1384 : ℚ), (104437/108544 : ℚ)]
            pairUpper := ![(99/932 : ℚ), (277/2776 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46745990973/5000000000000 : ℚ),(93491981947/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65955258827/1250000000000 : ℚ),(527642070617/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8829327/10000000000000 : ℚ),(551833/625000000000 : ℚ)⟩, ⟨(2473711/500000000000 : ℚ),(49474221/10000000000000 : ℚ)⟩, ⟨(9010961383529/10000000000000 : ℚ),(901096138353/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23485080981/10000000000000 : ℚ),(11742540491/5000000000000 : ℚ)⟩, ⟨(991819937/500000000000 : ℚ),(19836398741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1200394922479/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10645935836063/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-413287223515353/3476830000000000000 : ℚ), (-22529874376887/106790000000000000 : ℚ), (-2773791772084/1671142578125 : ℚ)]
            pairSlope := ![(28362586131209/1358136718750000 : ℚ), (264704281313831/13348750000000000 : ℚ), (4444934350209/1671142578125 : ℚ)]
            pairLower := ![(85/14848 : ℚ), (15/1384 : ℚ), (104437/108544 : ℚ)]
            pairUpper := ![(99/932 : ℚ), (277/2776 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85742494461/10000000000000 : ℚ),(42871247231/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241953087183/5000000000000 : ℚ),(483906174367/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6820483/10000000000000 : ℚ),(1705121/2500000000000 : ℚ)⟩, ⟨(39457241/10000000000000 : ℚ),(19728621/5000000000000 : ℚ)⟩, ⟨(8993599769763/10000000000000 : ℚ),(2248399942441/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5248594667/2500000000000 : ℚ),(20994378669/10000000000000 : ℚ)⟩, ⟨(3535459289/2000000000000 : ℚ),(8838648223/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2952077950713/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (27196062632703/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4343192686723/42188828125000000 : ℚ), (-6583808041569/55963000000000000 : ℚ), (-12877821524062663/8894800000000000 : ℚ)]
            pairSlope := ![(30912626311457/1318400878906250 : ℚ), (172053968287299/8744218750000000 : ℚ), (132551095949613/54289550781250 : ℚ)]
            pairLower := ![(263/59648 : ℚ), (11/1824 : ℚ), (2119/2304 : ℚ)]
            pairUpper := ![(2417/22528 : ℚ), (131/1372 : ℚ), (52385/54272 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43412911039/5000000000000 : ℚ),(86825822079/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251815394747/5000000000000 : ℚ),(100726157899/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4362863/10000000000000 : ℚ),(272679/625000000000 : ℚ)⟩, ⟨(10162327/10000000000000 : ℚ),(1270291/1250000000000 : ℚ)⟩, ⟨(1994301931917/2500000000000 : ℚ),(7977207727669/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(24126583941/10000000000000 : ℚ),(12063291971/5000000000000 : ℚ)⟩, ⟨(704427641/400000000000 : ℚ),(8805345513/5000000000000 : ℚ)⟩, ⟨(1136093414543/1250000000000 : ℚ),(1817749463269/2000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-222655674001/16000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (10147563676987/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-497542065370579/5400170000000000000 : ℚ), (-29306182380609/279815000000000000 : ℚ), (-330434826146585371/222370000000000000 : ℚ)]
            pairSlope := ![(55297460445161/2636801757812500 : ℚ), (153000516563937/8744218750000000 : ℚ), (26921592448659/10857910156250 : ℚ)]
            pairLower := ![(263/59648 : ℚ), (11/1824 : ℚ), (2119/2304 : ℚ)]
            pairUpper := ![(2417/22528 : ℚ), (131/1372 : ℚ), (52385/54272 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7951988357/1000000000000 : ℚ),(79519883571/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57656611801/1250000000000 : ℚ),(461252894409/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(831629/2500000000000 : ℚ),(3326517/10000000000000 : ℚ)⟩, ⟨(7870667/10000000000000 : ℚ),(1967667/2500000000000 : ℚ)⟩, ⟨(992986486847/1250000000000 : ℚ),(7943891894777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21578613463/10000000000000 : ℚ),(2697326683/1250000000000 : ℚ)⟩, ⟨(15659296841/10000000000000 : ℚ),(7829648421/5000000000000 : ℚ)⟩, ⟨(2268169959529/2500000000000 : ℚ),(9072679838117/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3436938555529/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (29928796864893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7971538323839/16849875000000000 : ℚ), (-6583808041569/55963000000000000 : ℚ), (-2906391712021/1806640625000 : ℚ)]
            pairSlope := ![(40356621154421/1316396484375000 : ℚ), (172053968287299/8744218750000000 : ℚ), (4713032337021/1806640625000 : ℚ)]
            pairLower := ![(1895/119296 : ℚ), (11/1824 : ℚ), (4423/4608 : ℚ)]
            pairUpper := ![(167/1408 : ℚ), (131/1372 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50543214051/5000000000000 : ℚ),(101086428103/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(554236978979/10000000000000 : ℚ),(27711848949/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(138884889/10000000000000 : ℚ),(13888489/1000000000000 : ℚ)⟩, ⟨(10162327/10000000000000 : ℚ),(1270291/1250000000000 : ℚ)⟩, ⟨(8952659480661/10000000000000 : ℚ),(4476329740331/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(704427641/400000000000 : ℚ),(8805345513/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1299782706079/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (11198711259087/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-287550019835969/673995000000000000 : ℚ), (-29306182380609/279815000000000000 : ℚ), (-2988846601369/1806640625000 : ℚ)]
            pairSlope := ![(4536423970342/164549560546875 : ℚ), (153000516563937/8744218750000000 : ℚ), (4795487226369/1806640625000 : ℚ)]
            pairLower := ![(1895/119296 : ℚ), (11/1824 : ℚ), (4423/4608 : ℚ)]
            pairUpper := ![(167/1408 : ℚ), (131/1372 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92841621861/10000000000000 : ℚ),(46420810931/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254516164979/5000000000000 : ℚ),(509032329959/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(112902657/10000000000000 : ℚ),(56451329/5000000000000 : ℚ)⟩, ⟨(7870667/10000000000000 : ℚ),(1967667/2500000000000 : ℚ)⟩, ⟨(8934336171917/10000000000000 : ℚ),(4467168085959/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(15659296841/10000000000000 : ℚ),(7829648421/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-544506746967/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (1033788452967/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(733666114559/229302000000000000 : ℚ), (-79118618319157/835850000000000000 : ℚ), (-114149382447947319/78672500000000000 : ℚ)]
            pairSlope := ![(229266870151/11196386718750 : ℚ), (489310419297713/26120312500000000 : ℚ), (375669306565163/153657226562500 : ℚ)]
            pairLower := ![(-1/6400 : ℚ), (7/1376 : ℚ), (12495/13568 : ℚ)]
            pairUpper := ![(4579/45056 : ℚ), (257/2756 : ℚ), (12853/13312 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80074521611/10000000000000 : ℚ),(20018630403/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239302882631/5000000000000 : ℚ),(478605765263/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33/625000000000 : ℚ),(529/10000000000000 : ℚ)⟩, ⟨(6419407/10000000000000 : ℚ),(401213/625000000000 : ℚ)⟩, ⟨(1601124653407/2000000000000 : ℚ),(2001405816759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(20842443269/10000000000000 : ℚ),(2084244327/1000000000000 : ℚ)⟩, ⟨(8261055913/5000000000000 : ℚ),(16522111827/10000000000000 : ℚ)⟩, ⟨(9096100209169/10000000000000 : ℚ),(909610020917/1000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1025175478891/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9628894491799/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1636015436857/573255000000000000 : ℚ), (-70336835896963/835850000000000000 : ℚ), (-468656028086164987/314690000000000000 : ℚ)]
            pairSlope := ![(102249739471/5598193359375 : ℚ), (217300142026591/13060156250000000 : ℚ), (381513764354073/153657226562500 : ℚ)]
            pairLower := ![(-1/6400 : ℚ), (7/1376 : ℚ), (12495/13568 : ℚ)]
            pairUpper := ![(4579/45056 : ℚ), (257/2756 : ℚ), (12853/13312 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73226819919/10000000000000 : ℚ),(915335249/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218838511177/5000000000000 : ℚ),(87535404471/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(341/10000000000000 : ℚ),(171/5000000000000 : ℚ)⟩, ⟨(2464841/5000000000000 : ℚ),(4929683/10000000000000 : ℚ)⟩, ⟨(498294607851/625000000000 : ℚ),(7972713725617/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(18590862063/10000000000000 : ℚ),(1161928879/625000000000 : ℚ)⟩, ⟨(3668497787/2500000000000 : ℚ),(14673991149/10000000000000 : ℚ)⟩, ⟨(908015571213/1000000000000 : ℚ),(9080155712131/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3169290544717/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (5687876730537/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-58385772679841/200230000000000000 : ℚ), (-79118618319157/835850000000000000 : ℚ), (-33742745903491/20957031250000 : ℚ)]
            pairSlope := ![(2111198286813/78214843750000 : ℚ), (489310419297713/26120312500000000 : ℚ), (54699777153491/20957031250000 : ℚ)]
            pairLower := ![(197/17920 : ℚ), (7/1376 : ℚ), (26063/27136 : ℚ)]
            pairUpper := ![(317/2816 : ℚ), (257/2756 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11651803473/1250000000000 : ℚ),(18642885557/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(526655252827/10000000000000 : ℚ),(131663813207/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(51409833/10000000000000 : ℚ),(25704917/5000000000000 : ℚ)⟩, ⟨(6419407/10000000000000 : ℚ),(401213/625000000000 : ℚ)⟩, ⟨(1120991091619/1250000000000 : ℚ),(8967928732953/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13734784701/5000000000000 : ℚ),(27469569403/10000000000000 : ℚ)⟩, ⟨(8261055913/5000000000000 : ℚ),(16522111827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1196765358079/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10625440333409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10491537055073/40046000000000000 : ℚ), (-70336835896963/835850000000000000 : ℚ), (-468926605311/283203125000 : ℚ)]
            pairSlope := ![(1893170646367/78214843750000 : ℚ), (217300142026591/13060156250000000 : ℚ), (752129730311/283203125000 : ℚ)]
            pairLower := ![(197/17920 : ℚ), (7/1376 : ℚ), (26063/27136 : ℚ)]
            pairUpper := ![(317/2816 : ℚ), (257/2756 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85483239861/10000000000000 : ℚ),(42741619931/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(482974560609/10000000000000 : ℚ),(48297456061/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41030103/10000000000000 : ℚ),(5128763/1250000000000 : ℚ)⟩, ⟨(2464841/5000000000000 : ℚ),(4929683/10000000000000 : ℚ)⟩, ⟨(8949856602961/10000000000000 : ℚ),(4474928301481/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12313830937/5000000000000 : ℚ),(39404259/16000000000 : ℚ)⟩, ⟨(3668497787/2500000000000 : ℚ),(14673991149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,1/2,-1/4,3/4] : Fin 4 → ℝ) i) ((![31/32,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,1/2,-1/4,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![31/32,1,-1/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,1/2,-1/4,3/4] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![31/32,1,-1/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart047
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,3/4,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![15/16,1/2,-1/4,3/4] : Fin 4 → ℝ) i) ((![31/32,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart028.checkedPacket, HlawkaHalfFarEta12CoverPart047.checkedPacket⟩

#print axioms solution
