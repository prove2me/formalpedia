-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_014_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:34:50.457373+00:00
-- url     : https://prove2.me/submissions/62efda6b-355b-4b8a-8693-fbd76aeee043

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
namespace HlawkaHalfFarEta12CoverPart039
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (7/8 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 1 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-1779547219597/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (19774336256181/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1888812963393/455000000000000 : ℚ), (-53966946502619/39950000000000000 : ℚ), (-590038692022551/1240000000000000 : ℚ)]
          pairSlope := ![(-2221746125419/28437500000000 : ℚ), (145678441393397/1248437500000000 : ℚ), (5078118944167/3875000000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/86 : ℚ), (29/64 : ℚ)]
          pairUpper := ![(15/304 : ℚ), (97/352 : ℚ), (269/320 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6542453013/1250000000000 : ℚ),(10467924821/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366191412151/10000000000000 : ℚ),(45773926519/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(592540063/2000000000000 : ℚ),(740675079/2500000000000 : ℚ)⟩, ⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-664836350987/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (7309488011309/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(140331102719/36400000000000 : ℚ), (-2978408103741/2350000000000000 : ℚ), (-9289241447823/19375000000000 : ℚ)]
          pairSlope := ![(-4150017880509/56875000000000 : ℚ), (502169328683/4589843750000 : ℚ), (633726797693/484375000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/86 : ℚ), (29/64 : ℚ)]
          pairUpper := ![(15/304 : ℚ), (97/352 : ℚ), (269/320 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47488310783/10000000000000 : ℚ),(92750607/19531250000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332249455059/10000000000000 : ℚ),(16612472753/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2548875409/10000000000000 : ℚ),(254887541/1000000000000 : ℚ)⟩, ⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-1034472967197/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (14052941469279/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1189079317311/205000000000000 : ℚ), (863887129947/850000000000000 : ℚ), (-37602920951171/110000000000000 : ℚ)]
          pairSlope := ![(-229121894363/3203125000000 : ℚ), (4506961238913/53125000000000 : ℚ), (453882524231/412500000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/84 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(9/128 : ℚ), (27/112 : ℚ), (63/80 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1901604719/625000000000 : ℚ),(6085135101/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130119828419/5000000000000 : ℚ),(260239656839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(327911415553/625000000000 : ℚ),(5246582648849/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-382614656701/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (5142679935261/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2204755584297/410000000000000 : ℚ), (803899327879/850000000000000 : ℚ), (-3769127988799/11000000000000 : ℚ)]
          pairSlope := ![(-53555078513/800781250000 : ℚ), (4197678014271/53125000000000 : ℚ), (902080364917/825000000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/84 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(9/128 : ℚ), (27/112 : ℚ), (63/80 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13664809167/5000000000000 : ℚ),(5465923667/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1870065431/80000000000 : ℚ),(58439544719/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(1296071782461/2500000000000 : ℚ),(1036857425969/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/4 : ℚ)
      (.split 0 (13/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-13111225555727/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (2781383975073/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(688921700571/170000000000000 : ℚ), (-2642186850379/44750000000000 : ℚ), (-387764522090949/598000000000000 : ℚ)]
            pairSlope := ![(148392690723/2656250000000 : ℚ), (4027977389997/11187500000000 : ℚ), (14330193558801/9343750000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (1/5 : ℚ), (107/192 : ℚ)]
            pairUpper := ![(33/152 : ℚ), (71/176 : ℚ), (139/160 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385624281049/10000000000000 : ℚ),(7712485621/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1287677766237/10000000000000 : ℚ),(643838883119/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(2062637371899/10000000000000 : ℚ),(20626373719/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(80905855513/5000000000000 : ℚ),(161811711027/10000000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-1016576958283/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (26671518149573/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3170639991697/850000000000000 : ℚ), (-51256914413197/895000000000000 : ℚ), (-981365925942799/1495000000000000 : ℚ)]
            pairSlope := ![(344450116139/6640625000000 : ℚ), (3872725730423/11187500000000 : ℚ), (1436463012939/934375000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (1/5 : ℚ), (107/192 : ℚ)]
            pairUpper := ![(33/152 : ℚ), (71/176 : ℚ), (139/160 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72612639877/2000000000000 : ℚ),(181531599693/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1212341734071/10000000000000 : ℚ),(151542716759/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(2003212445447/10000000000000 : ℚ),(250401555681/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(37478610087/2500000000000 : ℚ),(149914440349/10000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-9362402860129/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (56248878566709/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(20112709621/5343750000000 : ℚ), (-296580985243921/7710000000000000 : ℚ), (-1472552791535879/2450000000000000 : ℚ)]
            pairSlope := ![(5476948823243/106875000000000 : ℚ), (274572773952433/963750000000000 : ℚ), (7027433630151/4785156250000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (55/344 : ℚ), (137/256 : ℚ)]
            pairUpper := ![(263/1264 : ℚ), (4/11 : ℚ), (41/48 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137682395001/5000000000000 : ℚ),(275364790003/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1041645899383/10000000000000 : ℚ),(130205737423/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3606645273/250000000000 : ℚ),(144265810921/10000000000000 : ℚ)⟩, ⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-3606997641027/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (21441353859453/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5910395339149/1710000000000000 : ℚ), (-285683058709673/7710000000000000 : ℚ), (-744398889633111/1225000000000000 : ℚ)]
            pairSlope := ![(2537717200739/53437500000000 : ℚ), (52462493489461/192750000000000 : ℚ), (14071687961061/9570312500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (55/344 : ℚ), (137/256 : ℚ)]
            pairUpper := ![(263/1264 : ℚ), (4/11 : ℚ), (41/48 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257642688643/10000000000000 : ℚ),(64410672161/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(974606993611/10000000000000 : ℚ),(243651748403/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16671852833/1250000000000 : ℚ),(26674964533/2000000000000 : ℚ)⟩, ⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (13/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-2063570470677/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (59797838790783/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(879963463469/190000000000000 : ℚ), (-14615769568593/335000000000000 : ℚ), (-18366841154471/38000000000000 : ℚ)]
            pairSlope := ![(24168586513/371093750000 : ℚ), (25550428458433/83750000000000 : ℚ), (1551973037957/1187500000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (7/41 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(15/64 : ℚ), (3/8 : ℚ), (33/40 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151733122843/5000000000000 : ℚ),(303466245687/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(553683692507/5000000000000 : ℚ),(221473477003/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(118974984461/200000000000 : ℚ),(5948749223051/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-3982257700397/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (22835227474411/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(813385850771/190000000000000 : ℚ), (-7053669867469/167500000000000 : ℚ), (-92525317438867/190000000000000 : ℚ)]
            pairSlope := ![(180153103313/2968750000000 : ℚ), (3056874788429/10468750000000 : ℚ), (580879576303/445312500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (7/41 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(15/64 : ℚ), (3/8 : ℚ), (33/40 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142223489299/5000000000000 : ℚ),(284446978599/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2594912213/25000000000 : ℚ),(1037964885201/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(589180491683/1000000000000 : ℚ),(5891804916831/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-7725306472561/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (49837663241073/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1555387999907/372000000000000 : ℚ), (-427357591398689/14372500000000000 : ℚ), (-15986629870499/33500000000000 : ℚ)]
            pairSlope := ![(6733688563753/116250000000000 : ℚ), (17812593889503/71862500000000 : ℚ), (1693134228021/1308593750000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (47/336 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(145/656 : ℚ), (29/85 : ℚ), (157/192 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181771917/8000000000 : ℚ),(227214896251/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(922919689649/10000000000000 : ℚ),(18458393793/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(9875933641/2000000000000 : ℚ),(24689834103/5000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(169845185119/10000000000000 : ℚ),(1061532407/62500000000 : ℚ)⟩, ⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-593141725433/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (3785996710617/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1791361674419/465000000000000 : ℚ), (-409956541747097/14372500000000000 : ℚ), (-322044947748881/670000000000000 : ℚ)]
            pairSlope := ![(625724357249/11625000000000 : ℚ), (10595613806001/44914062500000 : ℚ), (2702962828521/2093750000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (47/336 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(145/656 : ℚ), (29/85 : ℚ), (157/192 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21183633051/1000000000000 : ℚ),(211836330511/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(860453797867/10000000000000 : ℚ),(215113449467/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(44754436827/10000000000000 : ℚ),(11188609207/2500000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15749850939/1000000000000 : ℚ),(157498509391/10000000000000 : ℚ)⟩, ⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-1/16 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/4 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 0 (13/16 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (13/16 : ℚ)

private def cell1000Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-1190115133573/40000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (8456972289111/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(187985137009/48750000000000 : ℚ), (-50290204558203/6485000000000000 : ℚ), (-880634861287341/867500000000000 : ℚ)]
        pairSlope := ![(-724543340399/48750000000000 : ℚ), (28357248991819/202656250000000 : ℚ), (1336071983859/677734375000 : ℚ)]
        pairLower := ![(-23/152 : ℚ), (1/17 : ℚ), (71/96 : ℚ)]
        pairUpper := ![(2/19 : ℚ), (97/352 : ℚ), (589/640 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87508465703/5000000000000 : ℚ),(175016931407/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195763247433/2500000000000 : ℚ),(783052989733/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(15262563311/2500000000000 : ℚ),(12210050649/2000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(4428587321027/10000000000000 : ℚ),(1107146830257/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩, ⟨(7991445944651/10000000000000 : ℚ),(1997861486163/2500000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-454676535381/16000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (3196747058219/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(1359759354913/390000000000000 : ℚ), (-23712487412167/3242500000000000 : ℚ), (-1796333232133009/1735000000000000 : ℚ)]
        pairSlope := ![(-333193403879/24375000000000 : ℚ), (53236802306743/405312500000000 : ℚ), (168564520728/84716796875 : ℚ)]
        pairLower := ![(-23/152 : ℚ), (1/17 : ℚ), (71/96 : ℚ)]
        pairUpper := ![(2/19 : ℚ), (97/352 : ℚ), (589/640 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4059611923/250000000000 : ℚ),(162384476921/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(363266711161/5000000000000 : ℚ),(726533422323/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(694371193/125000000000 : ℚ),(55549695441/10000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(872458069349/2000000000000 : ℚ),(2181145173373/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩, ⟨(7958333455609/10000000000000 : ℚ),(795833345561/1000000000000 : ℚ)⟩] }
    )
    (.split 1 (1/8 : ℚ)
      (.split 0 (25/32 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-10516851088161/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (2420857067409/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2168579800229/700000000000000 : ℚ), (-620197353220711/42290000000000000 : ℚ), (-31096445192121/21484375000000 : ℚ)]
            pairSlope := ![(1080687697977/87500000000000 : ℚ), (218064525972513/1321562500000000 : ℚ), (52580820192121/21484375000000 : ℚ)]
            pairLower := ![(-29/296 : ℚ), (7/69 : ℚ), (2157/2432 : ℚ)]
            pairUpper := ![(41/296 : ℚ), (97/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6186382993/200000000000 : ℚ),(309319149651/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1120767160837/10000000000000 : ℚ),(560383580419/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3775869449/2000000000000 : ℚ),(9439673623/5000000000000 : ℚ)⟩, ⟨(5185757113/2500000000000 : ℚ),(20743028453/10000000000000 : ℚ)⟩, ⟨(361629420547/500000000000 : ℚ),(7232588410941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(24043561433/5000000000000 : ℚ),(48087122867/10000000000000 : ℚ)⟩, ⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-4060499055253/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (4623944836951/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1952454824917/700000000000000 : ℚ), (-293916350199161/21145000000000000 : ℚ), (-15959230795741/10742187500000 : ℚ)]
            pairSlope := ![(989844043381/87500000000000 : ℚ), (205173816766149/1321562500000000 : ℚ), (26701418295741/10742187500000 : ℚ)]
            pairLower := ![(-29/296 : ℚ), (7/69 : ℚ), (2157/2432 : ℚ)]
            pairUpper := ![(41/296 : ℚ), (97/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145017823401/5000000000000 : ℚ),(290035646803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262724138463/2500000000000 : ℚ),(1050896553853/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16809015931/10000000000000 : ℚ),(4202253983/2500000000000 : ℚ)⟩, ⟨(18500548757/10000000000000 : ℚ),(9250274379/5000000000000 : ℚ)⟩, ⟨(7189324389921/10000000000000 : ℚ),(3594662194961/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10890389411/2500000000000 : ℚ),(8712311529/2000000000000 : ℚ)⟩, ⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-8319749405069/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (52218969829119/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(25441404945677/8560400000000000 : ℚ), (-54812465321281/6134000000000000 : ℚ), (-1685713310669/1171875000000 : ℚ)]
            pairSlope := ![(113932952429253/13375625000000000 : ℚ), (62868979367249/479218750000000 : ℚ), (2857588310669/1171875000000 : ℚ)]
            pairLower := ![(-31/304 : ℚ), (13/173 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(79/606 : ℚ), (177/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30587313989/1250000000000 : ℚ),(244698511913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483508979899/5000000000000 : ℚ),(967017959799/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21033807627/10000000000000 : ℚ),(5258451907/2500000000000 : ℚ)⟩, ⟨(18015761/19531250000 : ℚ),(9224069633/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10206035389/2500000000000 : ℚ),(40824141557/10000000000000 : ℚ)⟩, ⟨(240481481913/10000000000000 : ℚ),(120240740957/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-3198300039057/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (3972345876147/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(71456011565631/26751250000000000 : ℚ), (-257988382441/30670000000000 : ℚ), (-346017455587/234375000000 : ℚ)]
            pairSlope := ![(104232848519079/13375625000000000 : ℚ), (58812593599947/479218750000000 : ℚ), (580392455587/234375000000 : ℚ)]
            pairLower := ![(-31/304 : ℚ), (13/173 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(79/606 : ℚ), (177/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57112500697/2500000000000 : ℚ),(228450002789/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451402940471/5000000000000 : ℚ),(902805880943/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4691182319/2500000000000 : ℚ),(18764729277/10000000000000 : ℚ)⟩, ⟨(8104335943/10000000000000 : ℚ),(1013041993/1250000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36870139823/10000000000000 : ℚ),(2304383739/625000000000 : ℚ)⟩, ⟨(112220364293/5000000000000 : ℚ),(224440728587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (25/32 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-10240354640691/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (59514650068383/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(57802016163189/18500000000000000 : ℚ), (-267673266738479/25562500000000000 : ℚ), (-34299799925149/24218750000000 : ℚ)]
            pairSlope := ![(29526739438941/1156250000000000 : ℚ), (56274215260081/399414062500000 : ℚ), (58518549925149/24218750000000 : ℚ)]
            pairLower := ![(-129/1616 : ℚ), (14/169 : ℚ), (1061/1216 : ℚ)]
            pairUpper := ![(49/304 : ℚ), (89/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60237380239/2000000000000 : ℚ),(75296725299/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(551061574707/5000000000000 : ℚ),(220424629883/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10859268101/10000000000000 : ℚ),(5429634051/5000000000000 : ℚ)⟩, ⟨(12001943939/10000000000000 : ℚ),(600097197/500000000000 : ℚ)⟩, ⟨(432504769983/625000000000 : ℚ),(6920076319729/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(51960726983/2000000000000 : ℚ),(64950908729/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-3951795056983/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (22723912230481/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(209348502884031/74000000000000000 : ℚ), (-101004503473273/10225000000000000 : ℚ), (-17596579137771/12109375000000 : ℚ)]
            pairSlope := ![(108462372762739/4625000000000000 : ℚ), (337515498456747/2556250000000000 : ℚ), (29705954137771/12109375000000 : ℚ)]
            pairLower := ![(-129/1616 : ℚ), (14/169 : ℚ), (1061/1216 : ℚ)]
            pairUpper := ![(49/304 : ℚ), (89/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282271075497/10000000000000 : ℚ),(141135537749/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206581020277/2000000000000 : ℚ),(516452550693/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2392478159/2500000000000 : ℚ),(9569912637/10000000000000 : ℚ)⟩, ⟨(10596529717/10000000000000 : ℚ),(5298264859/5000000000000 : ℚ)⟩, ⟨(6873057459181/10000000000000 : ℚ),(3436528729591/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(121410655961/5000000000000 : ℚ),(242821311923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-8112897286679/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (51397708968549/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17867765873707/5870000000000000 : ℚ), (-63520846546327/10405000000000000 : ℚ), (-68864388559/48828125000 : ℚ)]
            pairSlope := ![(1427796698031/73375000000000 : ℚ), (58204337074311/520250000000000 : ℚ), (117692513559/48828125000 : ℚ)]
            pairLower := ![(-43/496 : ℚ), (1/17 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(3/20 : ℚ), (163/690 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238614626077/10000000000000 : ℚ),(119307313039/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(951809425343/10000000000000 : ℚ),(14872022271/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(2713902863/2000000000000 : ℚ),(3392378579/2500000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(203242246613/10000000000000 : ℚ),(101621123307/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-3117327632661/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (19540246359029/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3225331710733/1174000000000000 : ℚ), (-2380465317867/416200000000000 : ℚ), (-2826115345777/1953125000000 : ℚ)]
            pairSlope := ![(1308931998009/73375000000000 : ℚ), (216960868170561/2081000000000000 : ℚ), (4779240345777/1953125000000 : ℚ)]
            pairLower := ![(-43/496 : ℚ), (1/17 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(3/20 : ℚ), (163/690 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111333129737/5000000000000 : ℚ),(8906650379/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(888193016319/10000000000000 : ℚ),(346950397/3906250000 : ℚ)⟩]
            lowerPowers := ![⟨(12007805439/10000000000000 : ℚ),(4690549/3906250000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(1477307637/78125000000 : ℚ),(189095377537/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 3 (3/4 : ℚ)
private def cell1001RightLower : Fin 4 → ℚ := Function.update cell100RightLower 3 (3/4 : ℚ)

private def cell10010Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-772471875889/40000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (32210648086401/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(129774241324209/39872500000000000 : ℚ), (-964984419447/301250000000000 : ℚ), (-164463208099177/166000000000000 : ℚ)]
        pairSlope := ![(-50698320117003/2492031250000000 : ℚ), (5703049143693/60250000000000 : ℚ), (176222023535769/90781250000000 : ℚ)]
        pairLower := ![(-2/13 : ℚ), (2/57 : ℚ), (399/544 : ℚ)]
        pairUpper := ![(449/5056 : ℚ), (5/22 : ℚ), (175/192 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28399701319/2500000000000 : ℚ),(113598805277/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(596493483081/10000000000000 : ℚ),(298246741541/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(12769207159/2000000000000 : ℚ),(15961508949/2500000000000 : ℚ)⟩, ⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(433021828111/1000000000000 : ℚ),(4330218281111/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7240291453/5000000000000 : ℚ),(14480582907/10000000000000 : ℚ)⟩, ⟨(183095543363/10000000000000 : ℚ),(45773885841/2500000000000 : ℚ)⟩, ⟨(7785552075929/10000000000000 : ℚ),(778555207593/1000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-1463828514243/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (12078605223949/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(469104916825741/159490000000000000 : ℚ), (-179912703491/60250000000000 : ℚ), (-209576551381063/207500000000000 : ℚ)]
        pairSlope := ![(-46535756369037/2492031250000000 : ℚ), (6623624142069/75312500000000 : ℚ), (177782221835187/90781250000000 : ℚ)]
        pairLower := ![(-2/13 : ℚ), (2/57 : ℚ), (399/544 : ℚ)]
        pairUpper := ![(449/5056 : ℚ), (5/22 : ℚ), (175/192 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104559179587/10000000000000 : ℚ),(26139794897/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(549027510179/10000000000000 : ℚ),(27451375509/500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(908465199/156250000000 : ℚ),(58141772737/10000000000000 : ℚ)⟩, ⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(4263619982493/10000000000000 : ℚ),(2131809991247/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2565889821/2000000000000 : ℚ),(6414724553/5000000000000 : ℚ)⟩, ⟨(170022007479/10000000000000 : ℚ),(4250550187/250000000000 : ℚ)⟩, ⟨(774954590083/1000000000000 : ℚ),(7749545900831/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-2770930748759/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (26133035883813/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(3689927546401/1222500000000000 : ℚ), (-858560983187/1054000000000000 : ℚ), (-223278920030617/230000000000000 : ℚ)]
        pairSlope := ![(-8897840918743/382031250000000 : ℚ), (2905409635549/41171875000000 : ℚ), (688960793493/359375000000 : ℚ)]
        pairLower := ![(-5/32 : ℚ), (1/86 : ℚ), (93/128 : ℚ)]
        pairUpper := ![(835/10304 : ℚ), (13/64 : ℚ), (29/32 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81497963197/10000000000000 : ℚ),(40748981599/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483945108959/10000000000000 : ℚ),(3024656931/62500000000 : ℚ)⟩]
        lowerPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(5654675573/5000000000000 : ℚ),(11309351147/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-1043739989373/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (9739492293707/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(6672130226447/2445000000000000 : ℚ), (-3968075499673/5270000000000000 : ℚ), (-227536959808451/230000000000000 : ℚ)]
        pairSlope := ![(-4081373133929/191015625000000 : ℚ), (5366006031463/82343750000000 : ℚ), (347404821333/179687500000 : ℚ)]
        pairLower := ![(-5/32 : ℚ), (1/86 : ℚ), (93/128 : ℚ)]
        pairUpper := ![(835/10304 : ℚ), (13/64 : ℚ), (29/32 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37276428191/5000000000000 : ℚ),(74552856383/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13834506099/312500000000 : ℚ),(442704195169/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(9974054111/10000000000000 : ℚ),(311689191/312500000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell1001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10010Data) reserveBounds (by decide +kernel)

private def cell10011LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 0 (27/32 : ℚ)
private def cell10011RightLower : Fin 4 → ℚ := Function.update cell1001RightLower 0 (27/32 : ℚ)

private def cell100110Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-5/32 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-218963141925747/200000000000000 : ℚ), (-17/10 : ℚ), (-4342319026891/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (409323390666777/200000000000000 : ℚ), (27/10 : ℚ), (34675930354059/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(869913640689/1013750000000000 : ℚ), (-22610956067287/8405000000000000 : ℚ), (-29574928099947/20703125000000 : ℚ)]
          pairSlope := ![(-175324542679/12671875000000 : ℚ), (255694097541047/4202500000000000 : ℚ), (50278053099947/20703125000000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (17/347 : ℚ), (1911/2176 : ℚ)]
          pairUpper := ![(7/155 : ℚ), (7/44 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(6440092409579/10000000000000 : ℚ),(322004620479/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25543053099/2000000000000 : ℚ),(15964408187/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(60640502321/80000000000 : ℚ),(3790031395063/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80268357301/1250000000000 : ℚ),(642146858409/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23215082631/10000000000000 : ℚ),(2901885329/1250000000000 : ℚ)⟩, ⟨(2906179973/10000000000000 : ℚ),(1453089987/5000000000000 : ℚ)⟩, ⟨(1760616866177/2500000000000 : ℚ),(7042467464709/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2332754967/10000000000000 : ℚ),(291594371/1250000000000 : ℚ)⟩, ⟨(17473604041/2500000000000 : ℚ),(13978883233/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-89429561157927/80000000000000 : ℚ), (-7/4 : ℚ), (-1649306112913/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (165407976499623/80000000000000 : ℚ), (11/4 : ℚ), (521251666837/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3085273969353/4055000000000000 : ℚ), (-41618952219827/16810000000000000 : ℚ), (-30349774367517/20703125000000 : ℚ)]
          pairSlope := ![(-503763875693/40550000000000 : ℚ), (58454667179293/1050625000000000 : ℚ), (51052899367517/20703125000000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (17/347 : ℚ), (1911/2176 : ℚ)]
          pairUpper := ![(7/155 : ℚ), (7/44 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(6387825796993/10000000000000 : ℚ),(3193912898497/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29451894873/2500000000000 : ℚ),(117807579493/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(3759272193173/5000000000000 : ℚ),(7518544386347/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592331439587/10000000000000 : ℚ),(148082859897/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2074857147/1000000000000 : ℚ),(20748571471/10000000000000 : ℚ)⟩, ⟨(124967903/500000000000 : ℚ),(2499358061/10000000000000 : ℚ)⟩, ⟨(3498444136249/5000000000000 : ℚ),(6996888272499/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(399611001/2000000000000 : ℚ),(999027503/5000000000000 : ℚ)⟩, ⟨(996195959/156250000000 : ℚ),(63756541377/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-227213543082957/200000000000000 : ℚ), (-17/10 : ℚ), (-9074241236991/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (418967589646269/200000000000000 : ℚ), (27/10 : ℚ), (55152522993789/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(404767961603/705000000000000 : ℚ), (-111132878864509/8165000000000000 : ℚ), (-13867988305061/9575195312500 : ℚ)]
          pairSlope := ![(1969120158317/83718750000000 : ℚ), (573386858046673/4082500000000000 : ℚ), (23443183617561/9575195312500 : ℚ)]
          pairLower := ![(-19/832 : ℚ), (167/1388 : ℚ), (15447/17408 : ℚ)]
          pairUpper := ![(19/155 : ℚ), (5/22 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(835343908393/1250000000000 : ℚ),(1336550253429/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53377889629/2000000000000 : ℚ),(133444724073/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(7758659067523/10000000000000 : ℚ),(1939664766881/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1021343018403/10000000000000 : ℚ),(255335754601/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18504261/500000000000 : ℚ),(370085221/10000000000000 : ℚ)⟩, ⟨(16438149197/5000000000000 : ℚ),(6575259679/2000000000000 : ℚ)⟩, ⟨(7241978397933/10000000000000 : ℚ),(3620989198967/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(34573164893/10000000000000 : ℚ),(17286582447/5000000000000 : ℚ)⟩, ⟨(183095543363/10000000000000 : ℚ),(45773885841/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-92862797787463/80000000000000 : ℚ), (-7/4 : ℚ), (-3493955974079/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (33884242121081/16000000000000 : ℚ), (11/4 : ℚ), (4202253910283/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(846638729001/1645000000000000 : ℚ), (-20971120081061/1633000000000000 : ℚ), (-14234739738743/9575195312500 : ℚ)]
          pairSlope := ![(4140460325703/195343750000000 : ℚ), (107218570585599/816500000000000 : ℚ), (23809935051243/9575195312500 : ℚ)]
          pairLower := ![(-19/832 : ℚ), (167/1388 : ℚ), (15447/17408 : ℚ)]
          pairUpper := ![(19/155 : ℚ), (5/22 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(6633056984817/10000000000000 : ℚ),(3316528492409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249568283861/10000000000000 : ℚ),(124784141931/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(7700964118427/10000000000000 : ℚ),(1925241029607/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477528853441/5000000000000 : ℚ),(955057706883/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(153180421/5000000000000 : ℚ),(306360843/10000000000000 : ℚ)⟩, ⟨(7393316061/2500000000000 : ℚ),(5914652849/2000000000000 : ℚ)⟩, ⟨(7198831170441/10000000000000 : ℚ),(3599415585221/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6225729229/2000000000000 : ℚ),(15564323073/5000000000000 : ℚ)⟩, ⟨(170022007479/10000000000000 : ℚ),(4250550187/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-5559616554259/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (40513702359789/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(14540649951362777/6644370000000000000 : ℚ), (-12818937729201/4407500000000000 : ℚ), (-4754805396393829/3632500000000000 : ℚ)]
          pairSlope := ![(4661012826598/811080322265625 : ℚ), (760326812462043/8815000000000000 : ℚ), (6511219908481/2837890625000 : ℚ)]
          pairLower := ![(-473/5072 : ℚ), (2/57 : ℚ), (943/1088 : ℚ)]
          pairUpper := ![(1153/10112 : ℚ), (37/173 : ℚ), (973/1024 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163518133947/10000000000000 : ℚ),(40879533487/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(750253747403/10000000000000 : ℚ),(187563436851/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4131246677/2500000000000 : ℚ),(16524986709/10000000000000 : ℚ)⟩, ⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(6796472326667/10000000000000 : ℚ),(1699118081667/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(7109172853/2500000000000 : ℚ),(28436691413/10000000000000 : ℚ)⟩, ⟨(155388965909/10000000000000 : ℚ),(15538896591/1000000000000 : ℚ)⟩, ⟨(136117765713/156250000000 : ℚ),(8711537005633/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-2121347641389/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (15294973948881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6495243116810611/3322185000000000000 : ℚ), (-1489661499743/550937500000000 : ℚ), (-9742505017097347/7265000000000000 : ℚ)]
          pairSlope := ![(135663921761417/25954570312500000 : ℚ), (70436080958547/881500000000000 : ℚ), (33001625378139/14189453125000 : ℚ)]
          pairLower := ![(-473/5072 : ℚ), (2/57 : ℚ), (943/1088 : ℚ)]
          pairUpper := ![(1153/10112 : ℚ), (37/173 : ℚ), (973/1024 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75762415763/5000000000000 : ℚ),(151524831527/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139045217717/2000000000000 : ℚ),(347613044293/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14676591741/10000000000000 : ℚ),(7338295871/5000000000000 : ℚ)⟩, ⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(6748040691633/10000000000000 : ℚ),(3374020345817/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25511070179/10000000000000 : ℚ),(1275553509/500000000000 : ℚ)⟩, ⟨(143855992467/10000000000000 : ℚ),(35963998117/2500000000000 : ℚ)⟩, ⟨(86893127727/100000000000 : ℚ),(8689312772701/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-7072802468129/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (9428826022227/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3383025419241527/1653830000000000000 : ℚ), (-12818937729201/4407500000000000 : ℚ), (-17552479059457/11328125000000 : ℚ)]
          pairSlope := ![(210201492700111/10336437500000000 : ℚ), (760326812462043/8815000000000000 : ℚ), (28880604059457/11328125000000 : ℚ)]
          pairLower := ![(-681/10144 : ℚ), (2/57 : ℚ), (2031/2176 : ℚ)]
          pairUpper := ![(11/79 : ℚ), (37/173 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104011801001/5000000000000 : ℚ),(208023602003/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(436519723251/5000000000000 : ℚ),(873039446503/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6803497863/10000000000000 : ℚ),(850437233/1250000000000 : ℚ)⟩, ⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(4150570468839/5000000000000 : ℚ),(8301140937679/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(155388965909/10000000000000 : ℚ),(15538896591/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-2710781948893/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (17877652236191/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(304080542637309/165383000000000000 : ℚ), (-1489661499743/550937500000000 : ℚ), (-9019110581421/5664062500000 : ℚ)]
          pairSlope := ![(1915748855211/103364375000000 : ℚ), (70436080958547/881500000000000 : ℚ), (14683173081421/5664062500000 : ℚ)]
          pairLower := ![(-681/10144 : ℚ), (2/57 : ℚ), (2031/2176 : ℚ)]
          pairUpper := ![(11/79 : ℚ), (37/173 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96813641031/5000000000000 : ℚ),(193627282063/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81262055619/1000000000000 : ℚ),(812620556191/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5944004729/10000000000000 : ℚ),(594400473/1000000000000 : ℚ)⟩, ⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(8272567872773/10000000000000 : ℚ),(4136283936387/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(143855992467/10000000000000 : ℚ),(35963998117/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell100110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1001RightLower) (realVector cell10011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100110Data) reserveBounds (by decide +kernel)

private def cell100111Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-2646721465653/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (5077842835671/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(13655913403023/49615000000000000 : ℚ), (-2086487190027/2446000000000000 : ℚ), (-436075355345757/330500000000000 : ℚ)]
            pairSlope := ![(-8031236987601/387617187500000 : ℚ), (370199562843/9554687500000 : ℚ), (7440132174039/3227539062500 : ℚ)]
            pairLower := ![(-7/64 : ℚ), (2/87 : ℚ), (447/512 : ℚ)]
            pairUpper := ![(1047/81152 : ℚ), (17/128 : ℚ), (2065/2176 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19461187247/2500000000000 : ℚ),(77844748989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117542658233/2500000000000 : ℚ),(470170632933/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(188386167/5000000000000 : ℚ),(75354467/2000000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(9900523/1250000000000 : ℚ),(15840837/2000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(8681707414139/10000000000000 : ℚ),(434085370707/500000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-996107131611/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (9454245410269/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(762100274021/3100937500000000 : ℚ), (-2368269123647/3057500000000000 : ℚ), (-8936343269412067/6610000000000000 : ℚ)]
            pairSlope := ![(-7192269278857/387617187500000 : ℚ), (669808408749/19109375000000 : ℚ), (3017180660287/1291015625000 : ℚ)]
            pairLower := ![(-7/64 : ℚ), (2/87 : ℚ), (447/512 : ℚ)]
            pairUpper := ![(1047/81152 : ℚ), (17/128 : ℚ), (2065/2176 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71150509399/10000000000000 : ℚ),(355752547/50000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429738427739/10000000000000 : ℚ),(21486921387/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(311999963/10000000000000 : ℚ),(77999991/2500000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(31860347/5000000000000 : ℚ),(12744139/2000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(270594039111/312500000000 : ℚ),(8659009251553/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-3543348301163/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (30508921973133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(24703485613313/49910000000000000 : ℚ), (-2086487190027/2446000000000000 : ℚ), (-98800597391/63476562500 : ℚ)]
            pairSlope := ![(-11772460066/1218505859375 : ℚ), (370199562843/9554687500000 : ℚ), (162277159891/63476562500 : ℚ)]
            pairLower := ![(-11/128 : ℚ), (2/87 : ℚ), (959/1024 : ℚ)]
            pairUpper := ![(47/1268 : ℚ), (17/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104216126503/10000000000000 : ℚ),(13027015813/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(564980036539/10000000000000 : ℚ),(28249001827/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(188386167/5000000000000 : ℚ),(75354467/2000000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(684245951/5000000000000 : ℚ),(1368491903/10000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-53631265591/3200000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (11422229303089/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5419252693601/12477500000000000 : ℚ), (-2368269123647/3057500000000000 : ℚ), (-1015430224773/634765625000 : ℚ)]
            pairSlope := ![(-418495367537/48740234375000 : ℚ), (669808408749/19109375000000 : ℚ), (1650195849773/634765625000 : ℚ)]
            pairLower := ![(-11/128 : ℚ), (2/87 : ℚ), (959/1024 : ℚ)]
            pairUpper := ![(47/1268 : ℚ), (17/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(766160937/80000000000 : ℚ),(47885058563/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(519192241049/10000000000000 : ℚ),(10383844821/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(311999963/10000000000000 : ℚ),(77999991/2500000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1160622971/10000000000000 : ℚ),(290155743/2500000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-507721207853/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (24731179030953/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3449918441213/7675000000000000 : ℚ), (-22386575975279/64870000000000000 : ℚ), (-451283072700599/349875000000000 : ℚ)]
            pairSlope := ![(-916198833861/59960937500000 : ℚ), (122413664537851/4054375000000000 : ℚ), (31064710405111/13666992187500 : ℚ)]
            pairLower := ![(-43/432 : ℚ), (1/86 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(153/5888 : ℚ), (167/1388 : ℚ), (32855/34816 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37332441753/5000000000000 : ℚ),(74664883507/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457984796869/10000000000000 : ℚ),(45798479687/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3940839153/2000000000000 : ℚ),(9852097883/5000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(32781877/625000000000 : ℚ),(524510033/10000000000000 : ℚ)⟩, ⟨(16438149197/5000000000000 : ℚ),(6575259679/2000000000000 : ℚ)⟩, ⟨(4275540439727/5000000000000 : ℚ),(1710216175891/2000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-190935942671/16000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (1840420255949/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1527778210681/3837500000000000 : ℚ), (-20180038803513/64870000000000000 : ℚ), (-2311039065511793/1749375000000000 : ℚ)]
            pairSlope := ![(-408911787027/29980468750000 : ℚ), (110137074811987/4054375000000000 : ℚ), (31481083318517/13666992187500 : ℚ)]
            pairLower := ![(-43/432 : ℚ), (1/86 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(153/5888 : ℚ), (167/1388 : ℚ), (32855/34816 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13638281619/2000000000000 : ℚ),(2130981503/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418277330897/10000000000000 : ℚ),(209138665449/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17557308859/10000000000000 : ℚ),(877865443/500000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(437008597/10000000000000 : ℚ),(218504299/5000000000000 : ℚ)⟩, ⟨(7393316061/2500000000000 : ℚ),(5914652849/2000000000000 : ℚ)⟩, ⟨(2131582532683/2500000000000 : ℚ),(8526330130733/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-3499643954387/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (30271446221517/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(150760528213707/263905000000000000 : ℚ), (-22386575975279/64870000000000000 : ℚ), (-264145870207/170898437500 : ℚ)]
            pairSlope := ![(-72795403840509/16494062500000000 : ℚ), (122413664537851/4054375000000000 : ℚ), (435044307707/170898437500 : ℚ)]
            pairLower := ![(-193/2592 : ℚ), (1/86 : ℚ), (477/512 : ℚ)]
            pairUpper := ![(67/1288 : ℚ), (167/1388 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102930704539/10000000000000 : ℚ),(5146535227/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112116467487/2000000000000 : ℚ),(140145584359/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(899891691/1000000000000 : ℚ),(8998916911/10000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3416875361/10000000000000 : ℚ),(1708437681/5000000000000 : ℚ)⟩, ⟨(16438149197/5000000000000 : ℚ),(6575259679/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-264787972111/16000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (2266143270039/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(263140241710561/527810000000000000 : ℚ), (-20180038803513/64870000000000000 : ℚ), (-108577490751/68359375000 : ℚ)]
            pairSlope := ![(-6462482142879/1649406250000000 : ℚ), (110137074811987/4054375000000000 : ℚ), (176936865751/68359375000 : ℚ)]
            pairLower := ![(-193/2592 : ℚ), (1/86 : ℚ), (477/512 : ℚ)]
            pairUpper := ![(67/1288 : ℚ), (167/1388 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18913426579/2000000000000 : ℚ),(2955222903/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128758140343/2500000000000 : ℚ),(515032561373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(158057953/200000000000 : ℚ),(7902897651/10000000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(147369323/500000000000 : ℚ),(2947386461/10000000000000 : ℚ)⟩, ⟨(7393316061/2500000000000 : ℚ),(5914652849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-227213543082957/200000000000000 : ℚ), (-17/10 : ℚ), (-7092288165493/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (418967589646269/200000000000000 : ℚ), (27/10 : ℚ), (47225866577499/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(28462380164127/39941875000000000 : ℚ), (-2454019616637/323000000000000 : ℚ), (-358758419793/252929687500 : ℚ)]
        pairSlope := ![(785864845549/31204589843750 : ℚ), (5246786967037/50468750000000 : ℚ), (611688107293/252929687500 : ℚ)]
        pairLower := ![(-67/2560 : ℚ), (59/688 : ℚ), (1789/2048 : ℚ)]
        pairUpper := ![(83/644 : ℚ), (13/64 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(835343908393/1250000000000 : ℚ),(1336550253429/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52149177687/2500000000000 : ℚ),(208596710749/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(7758659067523/10000000000000 : ℚ),(1939664766881/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27329783899/312500000000 : ℚ),(874553084769/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(534754023/10000000000000 : ℚ),(66844253/1250000000000 : ℚ)⟩, ⟨(13176851397/10000000000000 : ℚ),(6588425699/5000000000000 : ℚ)⟩, ⟨(3470779731767/5000000000000 : ℚ),(1388311892707/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7916787779/2000000000000 : ℚ),(2473996181/625000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-92862797787463/80000000000000 : ℚ), (-7/4 : ℚ), (-2718388696517/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (33884242121081/16000000000000 : ℚ), (11/4 : ℚ), (17909560186749/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(204545682123477/319535000000000000 : ℚ), (-11473676794777/1615000000000000 : ℚ), (-1840561171041/1264648437500 : ℚ)]
        pairSlope := ![(568071353017/24963671875000 : ℚ), (1216735742279/12617187500000 : ℚ), (3105209608541/1264648437500 : ℚ)]
        pairLower := ![(-67/2560 : ℚ), (59/688 : ℚ), (1789/2048 : ℚ)]
        pairUpper := ![(83/644 : ℚ), (13/64 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(6633056984817/10000000000000 : ℚ),(3316528492409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97085310589/5000000000000 : ℚ),(194170621179/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(7700964118427/10000000000000 : ℚ),(1925241029607/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(814070917579/10000000000000 : ℚ),(40703545879/500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(445703251/10000000000000 : ℚ),(111425813/2500000000000 : ℚ)⟩, ⟨(2330798997/2000000000000 : ℚ),(5826997493/5000000000000 : ℚ)⟩, ⟨(3447395195729/5000000000000 : ℚ),(6894790391459/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(35729638221/10000000000000 : ℚ),(17864819111/5000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell100111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10011RightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100111Data) reserveBounds (by decide +kernel)

private theorem cell10011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1001RightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 0 cell100110Proof cell100111Proof

private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 3 cell10010Proof cell10011Proof

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 0 cell1000Proof cell1001Proof

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (13/16 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 0 (13/16 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-4921633321983/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (7504160529231/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(79483933978831/18070000000000000 : ℚ), (-11777451478209/4975000000000000 : ℚ), (-4428204997057/5000000000000 : ℚ)]
        pairSlope := ![(125798038091/70585937500000 : ℚ), (30743279913409/310937500000000 : ℚ), (1249251399679/687500000000 : ℚ)]
        pairLower := ![(-83/632 : ℚ), (1/41 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(35/256 : ℚ), (27/112 : ℚ), (143/160 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144753921233/10000000000000 : ℚ),(72376960617/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86853709829/1250000000000 : ℚ),(694829678633/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(52057673/12500000000 : ℚ),(41646138401/10000000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(461491137607/625000000000 : ℚ),(7383858201713/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-1873682375401/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (14133139318903/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(35943405917957/9035000000000000 : ℚ), (-21986900929909/9950000000000000 : ℚ), (-9011004309159/10000000000000 : ℚ)]
        pairSlope := ![(28969800781/17646484375000 : ℚ), (57277553257239/621875000000000 : ℚ), (628981062113/343750000000 : ℚ)]
        pairLower := ![(-83/632 : ℚ), (1/41 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(35/256 : ℚ), (27/112 : ℚ), (143/160 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16729306923/1250000000000 : ℚ),(26766891077/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(321207711793/5000000000000 : ℚ),(642415423587/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(37626410453/10000000000000 : ℚ),(18813205227/5000000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(3671251652889/5000000000000 : ℚ),(7342503305779/10000000000000 : ℚ)⟩] }
    )
    (.split 0 (25/32 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-9834266404183/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (58017549979827/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(613696034759/170000000000000 : ℚ), (-39813379384671/8975000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
          pairSlope := ![(12958627427/265625000000 : ℚ), (60275063115351/560937500000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (7/162 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(13/64 : ℚ), (27/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(289243129533/10000000000000 : ℚ),(144621564767/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10743990737/100000000000 : ℚ),(1074399073701/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-3792241257921/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (22135695774797/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(112566284661/34000000000000 : ℚ), (-37253378860213/8975000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
          pairSlope := ![(119955902697/2656250000000 : ℚ), (3511342331973/35058593750000 : ℚ), (3732592816247/1562500000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (7/162 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(13/64 : ℚ), (27/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67718593891/2500000000000 : ℚ),(54174875113/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1006167989763/10000000000000 : ℚ),(251541997441/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-6811652775011/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (46040506300917/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1231802582346483/465987500000000000 : ℚ), (-55621993273319/27165000000000000 : ℚ), (-830781604625849/662000000000000 : ℚ)]
            pairSlope := ![(184242991834503/7281054687500000 : ℚ), (582434272053361/6791250000000000 : ℚ), (43375817664941/19394531250000 : ℚ)]
            pairLower := ![(-91/1264 : ℚ), (1/41 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(1613/10368 : ℚ), (149/676 : ℚ), (9201/9728 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8013709147/400000000000 : ℚ),(50085682169/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170520393707/2000000000000 : ℚ),(106575246067/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8216647571/10000000000000 : ℚ),(2054161893/2500000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13160316033/2000000000000 : ℚ),(32900790083/5000000000000 : ℚ)⟩, ⟨(168557020427/10000000000000 : ℚ),(42139255107/2500000000000 : ℚ)⟩, ⟨(8603813060727/10000000000000 : ℚ),(1075476632591/1250000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-2608873269097/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (17446984471741/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1113361111860957/465987500000000000 : ℚ), (-20680735016671/10866000000000000 : ℚ), (-4252431434363677/3310000000000000 : ℚ)]
            pairSlope := ![(337562135104239/14562109375000000 : ℚ), (1080333651188623/13582500000000000 : ℚ), (732285094003/323242187500 : ℚ)]
            pairLower := ![(-91/1264 : ℚ), (1/41 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(1613/10368 : ℚ), (149/676 : ℚ), (9201/9728 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23293511331/1250000000000 : ℚ),(186348090649/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158608949743/2000000000000 : ℚ),(198261187179/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7203762323/10000000000000 : ℚ),(1800940581/2500000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14989022121/2500000000000 : ℚ),(11991217697/2000000000000 : ℚ)⟩, ⟨(31256390203/2000000000000 : ℚ),(19535243877/1250000000000 : ℚ)⟩, ⟨(2144971606993/2500000000000 : ℚ),(8579886427973/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-8893070042053/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (54456622905123/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(504209372709069/234515000000000000 : ℚ), (-55621993273319/27165000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
            pairSlope := ![(338362646292819/7328593750000000 : ℚ), (582434272053361/6791250000000000 : ℚ), (985934027223/390625000000 : ℚ)]
            pairLower := ![(-107/2528 : ℚ), (1/41 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(121/648 : ℚ), (149/676 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65390220897/2500000000000 : ℚ),(261560883589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252113994931/2500000000000 : ℚ),(40338239189/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1958114627/10000000000000 : ℚ),(489528657/2500000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(168557020427/10000000000000 : ℚ),(42139255107/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-3422919014869/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (20738408213039/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(230583902540483/117257500000000000 : ℚ), (-20680735016671/10866000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
            pairSlope := ![(155771395367067/3664296875000000 : ℚ), (1080333651188623/13582500000000000 : ℚ), (1002227208449/390625000000 : ℚ)]
            pairLower := ![(-107/2528 : ℚ), (1/41 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(121/648 : ℚ), (149/676 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122247107673/5000000000000 : ℚ),(244494215347/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471327459387/5000000000000 : ℚ),(37706196751/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(334347779/2000000000000 : ℚ),(104483681/625000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(31256390203/2000000000000 : ℚ),(19535243877/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-2778964280319/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (5236142884353/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(25838415672749/6710000000000000 : ℚ), (163404304061/222500000000000 : ℚ), (-68164798944793/77500000000000 : ℚ)]
        pairSlope := ![(-519195974081/52421875000000 : ℚ), (544272887613/8900000000000 : ℚ), (2189650112853/1210937500000 : ℚ)]
        pairLower := ![(-47/328 : ℚ), (-1/84 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(295/2624 : ℚ), (1/5 : ℚ), (683/768 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81734243537/10000000000000 : ℚ),(40867121769/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484828044847/10000000000000 : ℚ),(30301752803/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5269929901/1000000000000 : ℚ),(52699299011/10000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1710791633/625000000000 : ℚ),(27372666129/10000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(728552085743/1000000000000 : ℚ),(7285520857431/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-1046822139087/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (9757784671217/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(1060629135229/305000000000000 : ℚ), (60243004559/89000000000000 : ℚ), (-277379088224381/310000000000000 : ℚ)]
        pairSlope := ![(-86776627469/9531250000000 : ℚ), (2511113319183/44500000000000 : ℚ), (2204580756537/1210937500000 : ℚ)]
        pairLower := ![(-47/328 : ℚ), (-1/84 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(295/2624 : ℚ), (1/5 : ℚ), (683/768 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74773009933/10000000000000 : ℚ),(37386504967/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(443535666873/10000000000000 : ℚ),(221767833437/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(47820712121/10000000000000 : ℚ),(23910356061/5000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(12269588961/5000000000000 : ℚ),(24539177923/10000000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(1448583638799/2000000000000 : ℚ),(1810729548499/2500000000000 : ℚ)⟩] }
    )
    (.split 0 (27/32 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-5256998703137/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (39110876145207/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(485432575965769/188175000000000000 : ℚ), (-323290338191/805000000000000 : ℚ), (-388381371382873/310000000000000 : ℚ)]
            pairSlope := ![(13092324523621/735058593750000 : ℚ), (10760318820939/161000000000000 : ℚ), (338153070219/151367187500 : ℚ)]
            pairLower := ![(-209/2576 : ℚ), (1/166 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(743/5248 : ℚ), (1/5 : ℚ), (1451/1536 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77308804457/5000000000000 : ℚ),(30923521783/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72427548417/1000000000000 : ℚ),(724275484171/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11345957541/10000000000000 : ℚ),(5672978771/5000000000000 : ℚ)⟩, ⟨(5066151/5000000000000 : ℚ),(10132303/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(51013657961/10000000000000 : ℚ),(25506828981/5000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(2143807272587/2500000000000 : ℚ),(8575229090349/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-2003801728527/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (14750074855351/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(168019181732039/72375000000000000 : ℚ), (-298418456573/805000000000000 : ℚ), (-397580046356041/310000000000000 : ℚ)]
            pairSlope := ![(4602461047541/282714843750000 : ℚ), (4964232303831/80500000000000 : ℚ), (685034339181/302734375000 : ℚ)]
            pairLower := ![(-209/2576 : ℚ), (1/166 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(743/5248 : ℚ), (1/5 : ℚ), (1451/1536 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143128694893/10000000000000 : ℚ),(71564347447/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67045794797/1000000000000 : ℚ),(670457947971/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(400277489/400000000000 : ℚ),(5003468613/5000000000000 : ℚ)⟩, ⟨(7846983/10000000000000 : ℚ),(980873/1250000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(46263258157/10000000000000 : ℚ),(23131629079/5000000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(4275427490511/5000000000000 : ℚ),(8550854981023/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-6953982246529/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (46643898582207/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(15374200417931/6751000000000000 : ℚ), (-323290338191/805000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
            pairSlope := ![(76368373299569/2109687500000000 : ℚ), (10760318820939/161000000000000 : ℚ), (985934027223/390625000000 : ℚ)]
            pairLower := ![(-39/736 : ℚ), (1/166 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(7/41 : ℚ), (1/5 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102264444801/5000000000000 : ℚ),(204528889603/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86377589967/1000000000000 : ℚ),(863775899671/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1795867721/5000000000000 : ℚ),(3591735443/10000000000000 : ℚ)⟩, ⟨(5066151/5000000000000 : ℚ),(10132303/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-2664405829173/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (17682409430213/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6988722969819/3375500000000000 : ℚ), (-298418456573/805000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
            pairSlope := ![(70084558569177/2109687500000000 : ℚ), (4964232303831/80500000000000 : ℚ), (1002227208449/390625000000 : ℚ)]
            pairLower := ![(-39/736 : ℚ), (1/166 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(7/41 : ℚ), (1/5 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95157351041/5000000000000 : ℚ),(190314702083/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(803745883191/10000000000000 : ℚ),(100468235399/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(775271267/2500000000000 : ℚ),(3101085069/10000000000000 : ℚ)⟩, ⟨(7846983/10000000000000 : ℚ),(980873/1250000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-3947025785147/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (32653434193497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(147160943109881/59309375000000000 : ℚ), (311151247477/510000000000000 : ℚ), (-212581930854647/170000000000000 : ℚ)]
            pairSlope := ![(1265726585617/115838623046875 : ℚ), (538825444423/10625000000000 : ℚ), (111123892627/49804687500 : ℚ)]
            pairLower := ![(-59/656 : ℚ), (-1/84 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(1359/10624 : ℚ), (41/228 : ℚ), (483/512 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116088993679/10000000000000 : ℚ),(1451112421/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120938645161/2000000000000 : ℚ),(302346612903/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14985114479/10000000000000 : ℚ),(187313931/125000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1551582087/400000000000 : ℚ),(2424347011/625000000000 : ℚ)⟩, ⟨(48647702057/5000000000000 : ℚ),(19459080823/2000000000000 : ℚ)⟩, ⟨(2135838285357/2500000000000 : ℚ),(8543353141429/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1496517774273/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (12249562596953/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(422271754232147/189790000000000000 : ℚ), (1711294148879/3060000000000000 : ℚ), (-217608870707303/170000000000000 : ℚ)]
            pairSlope := ![(7389473033887/741367187500000 : ℚ), (11869650448103/255000000000000 : ℚ), (281384368777/124511718750 : ℚ)]
            pairLower := ![(-59/656 : ℚ), (-1/84 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(1359/10624 : ℚ), (41/228 : ℚ), (483/512 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26723531683/2500000000000 : ℚ),(106894126733/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556798299861/10000000000000 : ℚ),(278399149931/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(83030469/62500000000 : ℚ),(13284875041/10000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3499945933/1000000000000 : ℚ),(34999459331/10000000000000 : ℚ)⟩, ⟨(17859313973/2000000000000 : ℚ),(44648284933/5000000000000 : ℚ)⟩, ⟨(532405133373/625000000000 : ℚ),(8518482133969/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-5305185387519/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (39336215545917/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(182546225666207/79270000000000000 : ℚ), (311151247477/510000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
            pairSlope := ![(527185930179/19353027343750 : ℚ), (538825444423/10625000000000 : ℚ), (985934027223/390625000000 : ℚ)]
            pairLower := ![(-83/1312 : ℚ), (-1/84 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(103/664 : ℚ), (41/228 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156034864337/10000000000000 : ℚ),(78017432169/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145689687207/2000000000000 : ℚ),(182112109009/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(724435139/1250000000000 : ℚ),(5795481113/10000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8160498803/1250000000000 : ℚ),(2611359617/400000000000 : ℚ)⟩, ⟨(48647702057/5000000000000 : ℚ),(19459080823/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-2022510686487/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (14837565107651/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(82500806665217/39635000000000000 : ℚ), (1711294148879/3060000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
            pairSlope := ![(61738884863813/2477187500000000 : ℚ), (11869650448103/255000000000000 : ℚ), (1002227208449/390625000000 : ℚ)]
            pairLower := ![(-83/1312 : ℚ), (-1/84 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(103/664 : ℚ), (41/228 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144465049033/10000000000000 : ℚ),(72232524517/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33721738881/500000000000 : ℚ),(674434777621/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1262079511/2500000000000 : ℚ),(1009663609/2000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(59475780457/10000000000000 : ℚ),(29737890229/5000000000000 : ℚ)⟩, ⟨(17859313973/2000000000000 : ℚ),(44648284933/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (1/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-19885234362657/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (90384308408457/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-290546191847/122500000000000 : ℚ), (-2642186850379/44750000000000 : ℚ), (-2773557425121/2500000000000 : ℚ)]
          pairSlope := ![(1720765510067/15312500000000 : ℚ), (4027977389997/11187500000000 : ℚ), (9709835537853/4671875000000 : ℚ)]
          pairLower := ![(13/608 : ℚ), (1/5 : ℚ), (299/384 : ℚ)]
          pairUpper := ![(5/19 : ℚ), (71/176 : ℚ), (299/320 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(292429917097/5000000000000 : ℚ),(116971966839/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334756697809/2000000000000 : ℚ),(836891744523/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9681829/312500000000 : ℚ),(309818529/10000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(508882952927/1000000000000 : ℚ),(5088829529271/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(8325441375221/10000000000000 : ℚ),(4162720687611/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-310747361401/3200000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (34937319874611/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-816723369923/367500000000000 : ℚ), (-51256914413197/895000000000000 : ℚ), (-2833194630807/2500000000000 : ℚ)]
          pairSlope := ![(2414805641839/22968750000000 : ℚ), (3872725730423/11187500000000 : ℚ), (11796882402/5615234375 : ℚ)]
          pairLower := ![(13/608 : ℚ), (1/5 : ℚ), (299/384 : ℚ)]
          pairUpper := ![(5/19 : ℚ), (71/176 : ℚ), (299/320 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221962401/4000000000 : ℚ),(554906002501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15880599943/100000000000 : ℚ),(1588059994301/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(255628561/10000000000000 : ℚ),(127814281/5000000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(5025565074211/10000000000000 : ℚ),(1256391268553/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(8297233793699/10000000000000 : ℚ),(82972337937/100000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-5085131188903/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (21102339989601/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15093936954677/1495000000000000 : ℚ), (-2642186850379/44750000000000 : ℚ), (-4823124927707/3320312500000 : ℚ)]
          pairSlope := ![(7877640980933/46718750000000 : ℚ), (4027977389997/11187500000000 : ℚ), (8143437427707/3320312500000 : ℚ)]
          pairLower := ![(77/1216 : ℚ), (1/5 : ℚ), (683/768 : ℚ)]
          pairUpper := ![(47/152 : ℚ), (71/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(747813410131/10000000000000 : ℚ),(186953352533/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1953920369407/10000000000000 : ℚ),(7632501443/39062500000 : ℚ)⟩]
          lowerPowers := ![⟨(2905188457/5000000000000 : ℚ),(1162075383/2000000000000 : ℚ)⟩, ⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(728552085743/1000000000000 : ℚ),(7285520857431/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-9978507864749/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (40970744955393/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2862427376513/299000000000000 : ℚ), (-51256914413197/895000000000000 : ℚ), (-1237733229503/830078125000 : ℚ)]
          pairSlope := ![(297462741041/1868750000000 : ℚ), (3872725730423/11187500000000 : ℚ), (2067811354503/830078125000 : ℚ)]
          pairLower := ![(77/1216 : ℚ), (1/5 : ℚ), (683/768 : ℚ)]
          pairUpper := ![(47/152 : ℚ), (71/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(356375280883/5000000000000 : ℚ),(712750561767/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1862306588881/10000000000000 : ℚ),(931153294441/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2530767027/5000000000000 : ℚ),(1012306811/2000000000000 : ℚ)⟩, ⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(1448583638799/2000000000000 : ℚ),(1810729548499/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-14707448333567/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (74750779256949/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-202759466672021/117510000000000000 : ℚ), (-296580985243921/7710000000000000 : ℚ), (-2638508996988069/2450000000000000 : ℚ)]
          pairSlope := ![(18616229664751/183609375000000 : ℚ), (274572773952433/963750000000000 : ℚ), (9765903876633/4785156250000 : ℚ)]
          pairLower := ![(11/640 : ℚ), (55/344 : ℚ), (393/512 : ℚ)]
          pairUpper := ![(631/2528 : ℚ), (4/11 : ℚ), (89/96 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(432572009809/10000000000000 : ℚ),(43257200981/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1384273689943/10000000000000 : ℚ),(173034211243/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171820239/10000000000000 : ℚ),(2147753/125000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(4895882557259/10000000000000 : ℚ),(244794127863/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(14738768563/625000000000 : ℚ),(235820297009/10000000000000 : ℚ)⟩, ⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩, ⟨(815118384947/1000000000000 : ℚ),(8151183849471/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-5713842598587/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (28733363556117/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-63139872424977/39170000000000000 : ℚ), (-285683058709673/7710000000000000 : ℚ), (-1346898345914001/1225000000000000 : ℚ)]
          pairSlope := ![(5789922343197/61203125000000 : ℚ), (52462493489461/192750000000000 : ℚ), (4933241976207/2392578125000 : ℚ)]
          pairLower := ![(11/640 : ℚ), (55/344 : ℚ), (393/512 : ℚ)]
          pairUpper := ![(631/2528 : ℚ), (4/11 : ℚ), (89/96 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(408131614183/10000000000000 : ℚ),(51016451773/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1306061979823/10000000000000 : ℚ),(81628873739/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140228069/10000000000000 : ℚ),(14022807/1000000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(4831557148859/10000000000000 : ℚ),(241577857443/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(110005348399/5000000000000 : ℚ),(220010696799/10000000000000 : ℚ)⟩, ⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩, ⟨(8120385132997/10000000000000 : ℚ),(4060192566499/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (27/32 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-20614490255409/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (92457391055733/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-328728770153393/37965000000000000 : ℚ), (-41003371488019/922000000000000 : ℚ), (-327824970397/226562500000 : ℚ)]
            pairSlope := ![(180899268719/1186406250000 : ℚ), (34738029775647/115250000000000 : ℚ), (554387470397/226562500000 : ℚ)]
            pairLower := ![(25/416 : ℚ), (41/228 : ℚ), (227/256 : ℚ)]
            pairUpper := ![(23/79 : ℚ), (4/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(303154268461/5000000000000 : ℚ),(606308536923/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1712173908439/10000000000000 : ℚ),(42804347711/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5045288797/10000000000000 : ℚ),(2522644399/5000000000000 : ℚ)⟩, ⟨(48647702057/5000000000000 : ℚ),(19459080823/2000000000000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-8058960169467/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (35762497945933/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24862515296083/3037200000000000 : ℚ), (-39564678629931/922000000000000 : ℚ), (-6729780333/4531250000 : ℚ)]
            pairSlope := ![(3405206279761/23728125000000 : ℚ), (332253155509737/1152500000000000 : ℚ), (11261030333/4531250000 : ℚ)]
            pairLower := ![(25/416 : ℚ), (41/228 : ℚ), (227/256 : ℚ)]
            pairUpper := ![(23/79 : ℚ), (4/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(575640012103/10000000000000 : ℚ),(71955001513/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1625568088451/10000000000000 : ℚ),(406392022113/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(273973389/625000000000 : ℚ),(175342969/400000000000 : ℚ)⟩, ⟨(17859313973/2000000000000 : ℚ),(44648284933/5000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩]
            upperPowers := ![⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (1/32 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-13516541893907/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (70880392289259/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1459175878067693/306470000000000000 : ℚ), (-7942388703121/312500000000000 : ℚ), (-239160921151/166015625000 : ℚ)]
              pairSlope := ![(21827660621893/239429687500000 : ℚ), (2481320517803/12207031250000 : ℚ), (405176546151/166015625000 : ℚ)]
              pairLower := ![(73/1280 : ℚ), (55/344 : ℚ), (905/1024 : ℚ)]
              pairUpper := ![(265/1288 : ℚ), (35/128 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397545349819/10000000000000 : ℚ),(19877267491/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164074982151/1250000000000 : ℚ),(1312599857209/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(4380309567/10000000000000 : ℚ),(68442337/156250000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(3581882088471/5000000000000 : ℚ),(7163764176943/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(6997792069/500000000000 : ℚ),(139955841381/10000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-5242970688169/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (27203059394797/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-339731205177089/76617500000000000 : ℚ), (-7576055168713/312500000000000 : ℚ), (-214779939418/145263671875 : ℚ)]
              pairSlope := ![(20208994691277/239429687500000 : ℚ), (1172222837417/6103515625000 : ℚ), (360043611293/145263671875 : ℚ)]
              pairLower := ![(73/1280 : ℚ), (55/344 : ℚ), (905/1024 : ℚ)]
              pairUpper := ![(265/1288 : ℚ), (35/128 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46812238287/1250000000000 : ℚ),(374497906297/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1236502699763/10000000000000 : ℚ),(309125674941/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1897931147/5000000000000 : ℚ),(759172459/2000000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(1423930221931/2000000000000 : ℚ),(889956388707/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(129317568451/10000000000000 : ℚ),(32329392113/2500000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-22739324834359/200000000000000 : ℚ)]
              slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (98348328468027/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-37911032916463/1676600000000000 : ℚ), (-86468393505429/1510000000000000 : ℚ), (-110716754501/75683593750 : ℚ)]
              pairSlope := ![(6441034424931/32746093750000 : ℚ), (7771074355447/23593750000000 : ℚ), (186400348251/75683593750 : ℚ)]
              pairLower := ![(359/2560 : ℚ), (161/688 : ℚ), (1831/2048 : ℚ)]
              pairUpper := ![(13/46 : ℚ), (11/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(668803671597/10000000000000 : ℚ),(334401835799/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(910632671/5000000000 : ℚ),(1821265342001/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(6214656339/1250000000000 : ℚ),(49717250713/10000000000000 : ℚ)⟩, ⟨(24765727787/1250000000000 : ℚ),(198125822297/10000000000000 : ℚ)⟩, ⟨(1478079024897/2000000000000 : ℚ),(3695197562243/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(329762225709/10000000000000 : ℚ),(32976222571/1000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1781160072767/16000000000000 : ℚ)]
              slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (38110283133989/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-72249103077673/3353200000000000 : ℚ), (-41832301812741/755000000000000 : ℚ), (-1591305640007/1059570312500 : ℚ)]
              pairSlope := ![(1216722320511/6549218750000 : ℚ), (1860986293731/5898437500000 : ℚ), (2650875952507/1059570312500 : ℚ)]
              pairLower := ![(359/2560 : ℚ), (161/688 : ℚ), (1831/2048 : ℚ)]
              pairUpper := ![(13/46 : ℚ), (11/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127225719483/2000000000000 : ℚ),(79516074677/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1732285596999/10000000000000 : ℚ),(1732285597/10000000000 : ℚ)⟩]
              lowerPowers := ![⟨(45066084739/10000000000000 : ℚ),(2253304237/500000000000 : ℚ)⟩, ⟨(184248072809/10000000000000 : ℚ),(18424807281/1000000000000 : ℚ)⟩, ⟨(1837281011873/2500000000000 : ℚ),(7349124047493/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4837045891/156250000000 : ℚ),(12382837481/400000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-719658751883/8000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (84864637008459/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1315992639017/253500000000000 : ℚ), (-14615769568593/335000000000000 : ℚ), (-566549439369431/570000000000000 : ℚ)]
          pairSlope := ![(689253865841/4951171875000 : ℚ), (25550428458433/83750000000000 : ℚ), (3464714403023/1781250000000 : ℚ)]
          pairLower := ![(97/2528 : ℚ), (7/41 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (3/8 : ℚ), (73/80 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529160846971/10000000000000 : ℚ),(132290211743/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(196445919001/1250000000000 : ℚ),(1571567352009/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1502400067/10000000000000 : ℚ),(375600017/2500000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1952399852251/2500000000000 : ℚ),(1561919881801/2000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-7015820577063/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (32742995935331/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-124077393048811/25350000000000000 : ℚ), (-7053669867469/167500000000000 : ℚ), (-115520106008207/114000000000000 : ℚ)]
          pairSlope := ![(25921988229673/198046875000000 : ℚ), (3056874788429/10468750000000 : ℚ), (3495596954983/1781250000000 : ℚ)]
          pairLower := ![(97/2528 : ℚ), (7/41 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (3/8 : ℚ), (73/80 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(501130041217/10000000000000 : ℚ),(250565020609/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74415899853/500000000000 : ℚ),(1488317997061/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(638197843/5000000000000 : ℚ),(1276395687/10000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(971740747399/1250000000000 : ℚ),(7773925979193/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-24672573254187/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (103533070357071/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-226080189286229/12890000000000000 : ℚ), (-14615769568593/335000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
          pairSlope := ![(5382769262699/25175781250000 : ℚ), (25550428458433/83750000000000 : ℚ), (399224181153/166015625000 : ℚ)]
          pairLower := ![(449/5056 : ℚ), (7/41 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(11/32 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(725663919239/10000000000000 : ℚ),(18141597981/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(958639540343/5000000000000 : ℚ),(1917279080687/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7240291453/5000000000000 : ℚ),(14480582907/10000000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-9677564522567/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (40180054766863/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-107943537899263/6445000000000000 : ℚ), (-7053669867469/167500000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
          pairSlope := ![(255589011971/1258789062500 : ℚ), (3056874788429/10468750000000 : ℚ), (810528835241/332031250000 : ℚ)]
          pairLower := ![(449/5056 : ℚ), (7/41 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(11/32 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(691254608753/10000000000000 : ℚ),(345627304377/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(913183062883/5000000000000 : ℚ),(1826366125767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2565889821/2000000000000 : ℚ),(6414724553/5000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-2716330890597/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (71095187053269/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10454000275503/3160000000000000 : ℚ), (-427357591398689/14372500000000000 : ℚ), (-41391563185521/41875000000000 : ℚ)]
          pairSlope := ![(11813245285103/98750000000000 : ℚ), (17812593889503/71862500000000 : ℚ), (2028451715679/1046875000000 : ℚ)]
          pairLower := ![(37/1312 : ℚ), (47/336 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(353/1312 : ℚ), (29/85 : ℚ), (349/384 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199730212543/5000000000000 : ℚ),(399460425087/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1316577538023/10000000000000 : ℚ),(164572192253/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(327109611/5000000000000 : ℚ),(654219223/10000000000000 : ℚ)⟩, ⟨(9875933641/2000000000000 : ℚ),(24689834103/5000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(57756430601/2000000000000 : ℚ),(144391076503/5000000000000 : ℚ)⟩, ⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-5268696250087/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (27287923451811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9812881476987/3160000000000000 : ℚ), (-409956541747097/14372500000000000 : ℚ), (-337553615652917/335000000000000 : ℚ)]
          pairSlope := ![(11065382243103/98750000000000 : ℚ), (10595613806001/44914062500000 : ℚ), (639464944101/327148437500 : ℚ)]
          pairLower := ![(37/1312 : ℚ), (47/336 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(353/1312 : ℚ), (29/85 : ℚ), (349/384 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376335446433/10000000000000 : ℚ),(188167723217/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12403601569/100000000000 : ℚ),(1240360156901/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(547314173/10000000000000 : ℚ),(273657087/5000000000000 : ℚ)⟩, ⟨(44754436827/10000000000000 : ℚ),(11188609207/2500000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(67608671489/2500000000000 : ℚ),(270434685957/10000000000000 : ℚ)⟩, ⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (27/32 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-20095251313791/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (90984176383311/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-80743812142133/5797500000000000 : ℚ), (-177176853611559/5250500000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(13466218695671/72468750000000 : ℚ), (681580569362681/2625250000000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(835/10304 : ℚ), (103/664 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(13/41 : ℚ), (29/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118207360669/2000000000000 : ℚ),(295518401673/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(842446077623/5000000000000 : ℚ),(1684892155247/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5654675573/5000000000000 : ℚ),(11309351147/10000000000000 : ℚ)⟩, ⟨(8160498803/1250000000000 : ℚ),(2611359617/400000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-7852260182057/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (35176037038329/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-412722529986853/31161562500000000 : ℚ), (-851019125547333/26252500000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(4278582144214/24344970703125 : ℚ), (324637309554019/1312625000000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(835/10304 : ℚ), (103/664 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(13/41 : ℚ), (29/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70109465911/1250000000000 : ℚ),(560875727289/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1598910774469/10000000000000 : ℚ),(159891077447/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9974054111/10000000000000 : ℚ),(311689191/312500000000 : ℚ)⟩, ⟨(59475780457/10000000000000 : ℚ),(29737890229/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (1/32 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-13175102930777/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (69747706885941/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-25817843381819/3400100000000000 : ℚ), (-856468468271/44812500000000 : ℚ), (-233208556153/166015625000 : ℚ)]
              pairSlope := ![(24453725204173/212506250000000 : ℚ), (12841289778611/74687500000000 : ℚ), (399224181153/166015625000 : ℚ)]
              pairLower := ![(193/2624 : ℚ), (47/336 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(305/1328 : ℚ), (115/456 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193751513687/5000000000000 : ℚ),(3100024219/80000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1291624201591/10000000000000 : ℚ),(161453025199/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(272052307/312500000000 : ℚ),(348226953/400000000000 : ℚ)⟩, ⟨(9875933641/2000000000000 : ℚ),(24689834103/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(188353963599/10000000000000 : ℚ),(470884909/25000000000 : ℚ)⟩, ⟨(242481770139/10000000000000 : ℚ),(12124088507/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-5108108127581/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (26755668167701/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-2421085229723937/340010000000000000 : ℚ), (-65034519712201/3585000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
              pairSlope := ![(71189065370657/664082031250000 : ℚ), (12075593557559/74687500000000 : ℚ), (810528835241/332031250000 : ℚ)]
              pairLower := ![(193/2624 : ℚ), (47/336 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(305/1328 : ℚ), (115/456 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182432433127/5000000000000 : ℚ),(72972973251/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243233346979/2000000000000 : ℚ),(76010420931/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(152813619/200000000000 : ℚ),(7640680951/10000000000000 : ℚ)⟩, ⟨(44754436827/10000000000000 : ℚ),(11188609207/2500000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(87498348551/5000000000000 : ℚ),(174996697103/10000000000000 : ℚ)⟩, ⟨(226342309873/10000000000000 : ℚ),(113171154937/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-22308430746951/200000000000000 : ℚ)]
              slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (3886831098099/8000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1685348921261961/58970000000000000 : ℚ), (-26425893286171/555600000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
              pairSlope := ![(104211149067961/460703125000000 : ℚ), (8512980525077/28937500000000 : ℚ), (147129870451/60546875000 : ℚ)]
              pairLower := ![(815/5248 : ℚ), (145/672 : ℚ), (225/256 : ℚ)]
              pairUpper := ![(101/332 : ℚ), (37/114 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131226063217/2000000000000 : ℚ),(328065158043/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112466177607/625000000000 : ℚ),(1799458841713/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(65485057381/10000000000000 : ℚ),(32742528691/5000000000000 : ℚ)⟩, ⟨(159146308299/10000000000000 : ℚ),(1591463083/100000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(201170774319/5000000000000 : ℚ),(402341548639/10000000000000 : ℚ)⟩, ⟨(14974474067/312500000000 : ℚ),(95836634029/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-8733946947107/80000000000000 : ℚ)]
              slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (37640640757863/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-17738256885576817/648670000000000000 : ℚ), (-637099391095963/13890000000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
              pairSlope := ![(217409416707503/1013546875000000 : ℚ), (10160108119609/36171875000000 : ℚ), (1493999089567/605468750000 : ℚ)]
              pairLower := ![(815/5248 : ℚ), (145/672 : ℚ), (225/256 : ℚ)]
              pairUpper := ![(101/332 : ℚ), (37/114 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623853353363/10000000000000 : ℚ),(155963338341/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855469108133/5000000000000 : ℚ),(1710938216267/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(59662356323/10000000000000 : ℚ),(14915589081/2500000000000 : ℚ)⟩, ⟨(36849916993/2500000000000 : ℚ),(147399667973/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(94775057457/2500000000000 : ℚ),(379100229829/10000000000000 : ℚ)⟩, ⟨(56620853683/1250000000000 : ℚ),(90593365893/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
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
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1/4,0] : Fin 4 → ℝ) i) ((![7/8,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1/2,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1/2,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart039
end

section
namespace HlawkaHalfFarEta12CoverPart048
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 0 (31/32 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ)) 3 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellData : CertificateTree :=
  (.split 0 (63/64 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-60390069699/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (258887821977/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(29400850524643/16899500000000000 : ℚ), (19788845055771/12530000000000000 : ℚ), (-47314699059303/63500000000000 : ℚ)]
          pairSlope := ![(-586569321657/16503417968750 : ℚ), (289552187133/39156250000000 : ℚ), (16082426498047/9921875000000 : ℚ)]
          pairLower := ![(-19/116 : ℚ), (-9/116 : ℚ), (69/104 : ℚ)]
          pairUpper := ![(243/5632 : ℚ), (75/704 : ℚ), (679/832 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8880892601/10000000000000 : ℚ),(4440446301/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119855473137/10000000000000 : ℚ),(59927736569/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(75613292899/10000000000000 : ℚ),(756132929/100000000000 : ℚ)⟩, ⟨(5027918263/5000000000000 : ℚ),(10055836527/10000000000000 : ℚ)⟩, ⟨(3302954026907/10000000000000 : ℚ),(825738506727/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2062280779/10000000000000 : ℚ),(103114039/500000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(1155434697629/2000000000000 : ℚ),(2888586744073/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-4366511241/3200000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (2315103912099/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(66738661787209/42248750000000000 : ℚ), (17590207254793/12530000000000000 : ℚ), (-959594662228711/1270000000000000 : ℚ)]
          pairSlope := ![(-10736163887911/330068359375000 : ℚ), (1964167685887/293671875000000 : ℚ), (32277499396753/19843750000000 : ℚ)]
          pairLower := ![(-19/116 : ℚ), (-9/116 : ℚ), (69/104 : ℚ)]
          pairUpper := ![(243/5632 : ℚ), (75/704 : ℚ), (679/832 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15594683/20000000000 : ℚ),(7797341501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26307999001/2500000000000 : ℚ),(21046399201/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(69073733751/10000000000000 : ℚ),(8634216719/1250000000000 : ℚ)⟩, ⟨(2212317421/2500000000000 : ℚ),(1769853937/2000000000000 : ℚ)⟩, ⟨(1617943385231/5000000000000 : ℚ),(3235886770463/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1762361413/10000000000000 : ℚ),(881180707/5000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(5718771339443/10000000000000 : ℚ),(1429692834861/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-550010581023/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (9441251000757/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(341444850828697/168650000000000000 : ℚ), (19788845055771/12530000000000000 : ℚ), (-260290632407861/270000000000000 : ℚ)]
          pairSlope := ![(-14550324307057/658789062500000 : ℚ), (289552187133/39156250000000 : ℚ), (1602605518891/843750000000 : ℚ)]
          pairLower := ![(-33/232 : ℚ), (-9/116 : ℚ), (311/416 : ℚ)]
          pairUpper := ![(181/2816 : ℚ), (75/704 : ℚ), (365/416 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16176781793/10000000000000 : ℚ),(8088390897/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34967596299/2000000000000 : ℚ),(21854747687/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6457733099/1250000000000 : ℚ),(51661864793/10000000000000 : ℚ)⟩, ⟨(5027918263/5000000000000 : ℚ),(10055836527/10000000000000 : ℚ)⟩, ⟨(2279665160183/5000000000000 : ℚ),(4559330320367/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6049562889/10000000000000 : ℚ),(604956289/1000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(3512438636253/5000000000000 : ℚ),(7024877272507/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-40212676117/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (3414847249583/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(307239785870707/168650000000000000 : ℚ), (17590207254793/12530000000000000 : ℚ), (-106074070540021/108000000000000 : ℚ)]
          pairSlope := ![(-6633322372061/329394531250000 : ℚ), (1964167685887/293671875000000 : ℚ), (32312698227589/16875000000000 : ℚ)]
          pairLower := ![(-33/232 : ℚ), (-9/116 : ℚ), (311/416 : ℚ)]
          pairUpper := ![(181/2816 : ℚ), (75/704 : ℚ), (365/416 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(359041751/250000000000 : ℚ),(14361670041/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77610164763/5000000000000 : ℚ),(155220329527/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(937241201/200000000000 : ℚ),(46862060051/10000000000000 : ℚ)⟩, ⟨(2212317421/2500000000000 : ℚ),(1769853937/2000000000000 : ℚ)⟩, ⟨(280843533091/625000000000 : ℚ),(4493496529457/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1318458003/2500000000000 : ℚ),(5273832013/10000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(6979088700809/10000000000000 : ℚ),(697908870081/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-42512782353/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (5188802146587/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(661815224521/451400000000000 : ℚ), (478080031173/350000000000000 : ℚ), (-12585736190841/16718750000000 : ℚ)]
          pairSlope := ![(-103968321556/2755126953125 : ℚ), (69857394893/19140625000000 : ℚ), (1088652501283/668750000000 : ℚ)]
          pairLower := ![(-29/176 : ℚ), (-7/88 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(401/11264 : ℚ), (133/1408 : ℚ), (647/800 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1562969939/2500000000000 : ℚ),(6251879757/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150138951/15625000000 : ℚ),(96088928641/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76840536993/10000000000000 : ℚ),(38420268497/5000000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩, ⟨(3460351263287/10000000000000 : ℚ),(432543907911/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(49088489/400000000000 : ℚ),(613606113/5000000000000 : ℚ)⟩, ⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(5637656265853/10000000000000 : ℚ),(2818828132927/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-76349380167/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (1844008400861/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(15042180045313/11285000000000000 : ℚ), (15118674957/12500000000000 : ℚ), (-5105726429593/6687500000000 : ℚ)]
          pairSlope := ![(-95118463132/2755126953125 : ℚ), (8997564763/2734375000000 : ℚ), (2185126843973/1337500000000 : ℚ)]
          pairLower := ![(-29/176 : ℚ), (-7/88 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(401/11264 : ℚ), (133/1408 : ℚ), (647/800 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5453527153/10000000000000 : ℚ),(2726763577/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3352742547/400000000000 : ℚ),(20954640919/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14043153837/2000000000000 : ℚ),(35107884593/5000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩, ⟨(3393011841219/10000000000000 : ℚ),(169650592061/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1038705089/10000000000000 : ℚ),(103870509/1000000000000 : ℚ)⟩, ⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(697267335649/1250000000000 : ℚ),(5578138685193/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-407113421637/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (7812047791557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(6562330318609/3730000000000000 : ℚ), (478080031173/350000000000000 : ℚ), (-451681497974063/465000000000000 : ℚ)]
          pairSlope := ![(-89570594003/3642578125000 : ℚ), (69857394893/19140625000000 : ℚ), (554034594053/290625000000 : ℚ)]
          pairLower := ![(-101/704 : ℚ), (-7/88 : ℚ), (121/160 : ℚ)]
          pairUpper := ![(311/5632 : ℚ), (133/1408 : ℚ), (349/400 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2993481041/2500000000000 : ℚ),(2394784833/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28933510339/2000000000000 : ℚ),(9041721981/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13217871887/2500000000000 : ℚ),(52871487549/10000000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(401479991/1000000000000 : ℚ),(4014799911/10000000000000 : ℚ)⟩, ⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(6919371942449/10000000000000 : ℚ),(138387438849/200000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-147998668283/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (2809875522443/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5909444568429/3730000000000000 : ℚ), (15118674957/12500000000000 : ℚ), (-76704299307617/77500000000000 : ℚ)]
          pairSlope := ![(-163189938461/7285156250000 : ℚ), (8997564763/2734375000000 : ℚ), (74478494203/38750000000 : ℚ)]
          pairLower := ![(-101/704 : ℚ), (-7/88 : ℚ), (121/160 : ℚ)]
          pairUpper := ![(311/5632 : ℚ), (133/1408 : ℚ), (349/400 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10571333447/10000000000000 : ℚ),(1321416681/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1995650229/156250000000 : ℚ),(127721614657/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2998741173/625000000000 : ℚ),(47979858769/10000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(694702383/2000000000000 : ℚ),(868377979/2500000000000 : ℚ)⟩, ⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(6872344913111/10000000000000 : ℚ),(859043114139/1250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cellData) reserveBounds (by decide +kernel)

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![31/32,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/16,3/4] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![31/32,0,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/16,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![31/32,0,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/16,3/4] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart048
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1/4,0] : Fin 4 → ℝ) i) ((![7/8,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![31/32,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/16,3/4] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart039.checkedPacket, HlawkaHalfFarEta12CoverPart048.checkedPacket⟩

#print axioms solution
