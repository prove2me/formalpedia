-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_008_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:07:22.429602+00:00
-- url     : https://prove2.me/submissions/8aff0798-68f7-43e5-96f8-6ee105b6b2a2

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
namespace HlawkaHalfFarEta12CoverPart018
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 1 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ)) 0 (1/4 : ℚ)) 1 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (5/16 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-152109027303861/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (325423614483369/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33036703643/906250000000 : ℚ), (-43581717320825077/38945000000000000 : ℚ), (-158378545334527/160000000000000 : ℚ)]
            pairSlope := ![(726793537593/2265625000000 : ℚ), (505996079605587/243406250000000 : ℚ), (2412894976671/1250000000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (251/307 : ℚ), (97/128 : ℚ)]
            pairUpper := ![(41/96 : ℚ), (287/320 : ℚ), (113/128 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44737949207/100000000000 : ℚ),(4473794920701/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6026363231173/10000000000000 : ℚ),(3013181615587/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(5805577597293/10000000000000 : ℚ),(2902788798647/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-61707101343857/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (130619802828141/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10216795939343/290000000000000 : ℚ), (-89039327936087467/77890000000000000 : ℚ), (-161433592552571/160000000000000 : ℚ)]
            pairSlope := ![(1396171738719/4531250000000 : ℚ), (511434429312093/243406250000000 : ℚ), (2433647753147/1250000000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (251/307 : ℚ), (97/128 : ℚ)]
            pairUpper := ![(41/96 : ℚ), (287/320 : ℚ), (113/128 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1101912523997/2500000000000 : ℚ),(4407650095989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1187452752983/2000000000000 : ℚ),(1484315941229/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(718426286777/1250000000000 : ℚ),(5747410294217/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-176694129000849/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (357616260575973/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2362520424884421/20210000000000000 : ℚ), (-43581717320825077/38945000000000000 : ℚ), (-308291465958447/265000000000000 : ℚ)]
            pairSlope := ![(35902012980363/63156250000000 : ℚ), (505996079605587/243406250000000 : ℚ), (2207783739473/1035156250000 : ℚ)]
            pairLower := ![(557/2272 : ℚ), (251/307 : ℚ), (419/512 : ℚ)]
            pairUpper := ![(13/24 : ℚ), (287/320 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2598443073541/5000000000000 : ℚ),(5196886147083/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6622523343999/10000000000000 : ℚ),(413907709/625000000 : ℚ)⟩]
            lowerPowers := ![⟨(14040628913/625000000000 : ℚ),(224650062609/10000000000000 : ℚ)⟩, ⟨(5805577597293/10000000000000 : ℚ),(2902788798647/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-71879860130131/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (28788044116249/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2322455028193289/20210000000000000 : ℚ), (-89039327936087467/77890000000000000 : ℚ), (-315163043159421/265000000000000 : ℚ)]
            pairSlope := ![(174992347670313/315781250000000 : ℚ), (511434429312093/243406250000000 : ℚ), (1116620765067/517578125000 : ℚ)]
            pairLower := ![(557/2272 : ℚ), (251/307 : ℚ), (419/512 : ℚ)]
            pairUpper := ![(13/24 : ℚ), (287/320 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5134275723579/10000000000000 : ℚ),(256713786179/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6542737299147/10000000000000 : ℚ),(1635684324787/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26175133199/1250000000000 : ℚ),(209401065593/10000000000000 : ℚ)⟩, ⟨(718426286777/1250000000000 : ℚ),(5747410294217/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-148589573340723/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (320662251956511/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-39933618228187/818750000000000 : ℚ), (-4395588956722121/4450000000000000 : ℚ), (-155100154465739/149000000000000 : ℚ)]
          pairSlope := ![(42917683704057/102343750000000 : ℚ), (1069714210861583/556250000000000 : ℚ), (11636967887937/5820312500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (24/31 : ℚ), (193/256 : ℚ)]
          pairUpper := ![(2593/5024 : ℚ), (139/161 : ℚ), (1649/1792 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4370281568843/10000000000000 : ℚ),(1092570392211/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2969094925523/5000000000000 : ℚ),(5938189851047/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2505323335521/5000000000000 : ℚ),(5010646671043/10000000000000 : ℚ)⟩, ⟨(2331990797699/5000000000000 : ℚ),(4663981595399/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1676612857437/10000000000000 : ℚ),(838306428719/5000000000000 : ℚ)⟩, ⟨(3362637870373/5000000000000 : ℚ),(6725275740747/10000000000000 : ℚ)⟩, ⟨(399441478169/500000000000 : ℚ),(7988829563381/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-60253214487519/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (128652884010541/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-933488331184231/19650000000000000 : ℚ), (-559988672739067/556250000000000 : ℚ), (-3165083168823887/2980000000000000 : ℚ)]
          pairSlope := ![(31188553142453/76757812500000 : ℚ), (4315003488284307/2225000000000000 : ℚ), (23499775608729/11640625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (24/31 : ℚ), (193/256 : ℚ)]
          pairUpper := ![(2593/5024 : ℚ), (139/161 : ℚ), (1649/1792 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4303801034821/10000000000000 : ℚ),(2151900517411/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1169571672823/2000000000000 : ℚ),(1461964591029/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(989387119947/2000000000000 : ℚ),(618366949967/1250000000000 : ℚ)⟩, ⟨(287410554459/625000000000 : ℚ),(919713774269/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(405518288513/2500000000000 : ℚ),(1622073154053/10000000000000 : ℚ)⟩, ⟨(6676049399889/10000000000000 : ℚ),(667604939989/1000000000000 : ℚ)⟩, ⟨(7955679672591/10000000000000 : ℚ),(497229979537/625000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-131422683987089/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (11872364861079/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2290359363073/61562500000000 : ℚ), (-14580138249778421/14390000000000000 : ℚ), (-406746259994801/460000000000000 : ℚ)]
          pairSlope := ![(1005893500763/3078125000000 : ℚ), (1762005295135837/899375000000000 : ℚ), (518017718537/287500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (113/148 : ℚ), (229/320 : ℚ)]
          pairUpper := ![(277/640 : ℚ), (271/304 : ℚ), (55/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1932686529221/5000000000000 : ℚ),(3865373058443/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2748232606731/5000000000000 : ℚ),(5496465213463/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(4051826689783/10000000000000 : ℚ),(506478336223/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(521170050997/5000000000000 : ℚ),(208468020399/2000000000000 : ℚ)⟩, ⟨(7332607009107/10000000000000 : ℚ),(1833151752277/2500000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-53171002361747/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (118812343214719/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-70868904545583/1970000000000000 : ℚ), (-3716964489335883/3597500000000000 : ℚ), (-206875387094261/230000000000000 : ℚ)]
          pairSlope := ![(483374157757/1539062500000 : ℚ), (888969669343017/449687500000000 : ℚ), (162948292931/89843750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (113/148 : ℚ), (229/320 : ℚ)]
          pairUpper := ![(277/640 : ℚ), (271/304 : ℚ), (55/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3797928740123/10000000000000 : ℚ),(949482185031/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2700280527607/5000000000000 : ℚ),(1080112211043/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(996150929949/2500000000000 : ℚ),(3984603719797/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(499797915867/5000000000000 : ℚ),(199919166347/2000000000000 : ℚ)⟩, ⟨(1458119743933/2000000000000 : ℚ),(3645299359833/5000000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-31535151210837/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (332872211080179/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2003778043070899/16990000000000000 : ℚ), (-14580138249778421/14390000000000000 : ℚ), (-1649929160331307/1530000000000000 : ℚ)]
          pairSlope := ![(30722623095301/53093750000000 : ℚ), (1762005295135837/899375000000000 : ℚ), (608368410209/298828125000 : ℚ)]
          pairLower := ![(131/544 : ℚ), (113/148 : ℚ), (1007/1280 : ℚ)]
          pairUpper := ![(177/320 : ℚ), (271/304 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2318761118443/5000000000000 : ℚ),(4637522236887/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1541075051297/2500000000000 : ℚ),(6164300205189/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6689066149/312500000000 : ℚ),(214050116769/10000000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(654067643783/1250000000000 : ℚ),(1046508230053/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2021263240021/10000000000000 : ℚ),(1010631620011/5000000000000 : ℚ)⟩, ⟨(7332607009107/10000000000000 : ℚ),(1833151752277/2500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-64007984458219/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (133698511752091/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-394156895667641/3398000000000000 : ℚ), (-3716964489335883/3597500000000000 : ℚ), (-1684393286551741/1530000000000000 : ℚ)]
          pairSlope := ![(14985089617841/26546875000000 : ℚ), (888969669343017/449687500000000 : ℚ), (2458219581341/1195312500000 : ℚ)]
          pairLower := ![(131/544 : ℚ), (113/148 : ℚ), (1007/1280 : ℚ)]
          pairUpper := ![(177/320 : ℚ), (271/304 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4571998889871/10000000000000 : ℚ),(285749930617/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151930126991/250000000000 : ℚ),(6077205079641/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(49835531861/2500000000000 : ℚ),(39868425489/2000000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(5170155763781/10000000000000 : ℚ),(2585077881891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(196229384719/1000000000000 : ℚ),(1962293847191/10000000000000 : ℚ)⟩, ⟨(1458119743933/2000000000000 : ℚ),(3645299359833/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-37756725196719/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (74566575174771/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22886845537053/130000000000000 : ℚ), (-5211671199877049/4195000000000000 : ℚ), (-23504734298013719/20710000000000000 : ℚ)]
            pairSlope := ![(5702151233889/8125000000000 : ℚ), (93085247357767/41950000000000 : ℚ), (42474913139659/20224609375000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (263/307 : ℚ), (1451/1792 : ℚ)]
            pairUpper := ![(7/12 : ℚ), (37/40 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5552459587751/10000000000000 : ℚ),(694057448469/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3452156258091/5000000000000 : ℚ),(6904312516183/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(6585775272617/10000000000000 : ℚ),(3292887636309/5000000000000 : ℚ)⟩, ⟨(2827869758449/5000000000000 : ℚ),(5655739516899/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩, ⟨(3931114255583/5000000000000 : ℚ),(7862228511167/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-76892094367211/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (150248923860871/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-141503577681/812500000000 : ℚ), (-2133626900921529/1678000000000000 : ℚ), (-24017730352875473/20710000000000000 : ℚ)]
            pairSlope := ![(2794673939961/4062500000000 : ℚ), (117831875289371/52437500000000 : ℚ), (171781244357107/80898437500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (263/307 : ℚ), (1451/1792 : ℚ)]
            pairUpper := ![(7/12 : ℚ), (37/40 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5492292454799/10000000000000 : ℚ),(13730731137/25000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(682949653913/1000000000000 : ℚ),(6829496539131/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1633758215401/2500000000000 : ℚ),(1307006572321/2000000000000 : ℚ)⟩, ⟨(5596362909017/10000000000000 : ℚ),(2798181454509/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩, ⟨(978411020051/1250000000000 : ℚ),(7827288160409/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-209888397016353/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (398558744851743/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10542549661664453/35410000000000000 : ℚ), (-5211671199877049/4195000000000000 : ℚ), (-4324469551031037/3386500000000000 : ℚ)]
            pairSlope := ![(524800556198973/553281250000000 : ℚ), (93085247357767/41950000000000 : ℚ), (5977279096327/2645703125000 : ℚ)]
            pairLower := ![(1849/4544 : ℚ), (263/307 : ℚ), (6145/7168 : ℚ)]
            pairUpper := ![(2/3 : ℚ), (37/40 : ℚ), (83/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3086594073769/5000000000000 : ℚ),(6173188147539/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3690358748627/5000000000000 : ℚ),(1476143499451/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(882360765573/10000000000000 : ℚ),(441180382787/5000000000000 : ℚ)⟩, ⟨(6585775272617/10000000000000 : ℚ),(3292887636309/5000000000000 : ℚ)⟩, ⟨(206198036867/312500000000 : ℚ),(1319667435949/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩, ⟨(8539012211019/10000000000000 : ℚ),(426950610551/500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-85656060398773/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (160931778218849/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10522568158509103/35410000000000000 : ℚ), (-2133626900921529/1678000000000000 : ℚ), (-88567298978299807/67730000000000000 : ℚ)]
            pairSlope := ![(259379424692913/276640625000000 : ℚ), (117831875289371/52437500000000 : ℚ), (151408539365237/66142578125000 : ℚ)]
            pairLower := ![(1849/4544 : ℚ), (263/307 : ℚ), (6145/7168 : ℚ)]
            pairUpper := ![(2/3 : ℚ), (37/40 : ℚ), (83/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3059145014241/5000000000000 : ℚ),(6118290028483/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7315080828129/10000000000000 : ℚ),(731508082813/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16871399681/200000000000 : ℚ),(843569984051/10000000000000 : ℚ)⟩, ⟨(1633758215401/2500000000000 : ℚ),(1307006572321/2000000000000 : ℚ)⟩, ⟨(1309545808151/2000000000000 : ℚ),(1636932260189/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩, ⟨(2128518426959/2500000000000 : ℚ),(8514073707837/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-35188228795417/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (14266238160321/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-84906512871349/483750000000000 : ℚ), (-6539358964398449/5930000000000000 : ℚ), (-2579939295585833/2230000000000000 : ℚ)]
            pairSlope := ![(211667899103/302343750000 : ℚ), (1525550363813903/741250000000000 : ℚ), (370779944507/174218750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (51/62 : ℚ), (413/512 : ℚ)]
            pairUpper := ![(5849/10048 : ℚ), (142/161 : ℚ), (3337/3584 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161710610273/312500000000 : ℚ),(5174739528737/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6604739889037/10000000000000 : ℚ),(3302369944519/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(590176501777/1000000000000 : ℚ),(5901765017771/10000000000000 : ℚ)⟩, ⟨(5598043190353/10000000000000 : ℚ),(2799021595177/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2320092960783/10000000000000 : ℚ),(145005810049/625000000000 : ℚ)⟩, ⟨(3562203031351/5000000000000 : ℚ),(7124406062703/10000000000000 : ℚ)⟩, ⟨(8246471365403/10000000000000 : ℚ),(2061617841351/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-71567882674943/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (143542345475243/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-470326809823697/2709000000000000 : ℚ), (-6678139755017123/5930000000000000 : ℚ), (-1318634737371829/1115000000000000 : ℚ)]
            pairSlope := ![(290449583079121/423281250000000 : ℚ), (6165885524557409/2965000000000000 : ℚ), (9376011294853/4355468750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (51/62 : ℚ), (413/512 : ℚ)]
            pairUpper := ![(5849/10048 : ℚ), (142/161 : ℚ), (3337/3584 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5111991619637/10000000000000 : ℚ),(2555995809819/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(407790754191/625000000000 : ℚ),(6524652067057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5844412193161/10000000000000 : ℚ),(2922206096581/5000000000000 : ℚ)⟩, ⟨(692277572887/1250000000000 : ℚ),(5538220583097/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1129082017251/5000000000000 : ℚ),(2258164034503/10000000000000 : ℚ)⟩, ⟨(176995325489/250000000000 : ℚ),(7079813019561/10000000000000 : ℚ)⟩, ⟨(4108540476527/5000000000000 : ℚ),(1643416190611/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-195818549727311/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (381521225877453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-38527354135871/135000000000000 : ℚ), (-2535919739643391/2150000000000000 : ℚ), (-2395406575498687/1952500000000000 : ℚ)]
            pairSlope := ![(3875931809849/4218750000000 : ℚ), (5769099300476351/2687500000000000 : ℚ), (841170287209/381347656250 : ℚ)]
            pairLower := ![(13/32 : ℚ), (105/124 : ℚ), (853/1024 : ℚ)]
            pairUpper := ![(407/628 : ℚ), (145/161 : ℚ), (211/224 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46074952877/80000000000 : ℚ),(2879684554813/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7065207886619/10000000000000 : ℚ),(353260394331/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(6382231565049/10000000000000 : ℚ),(127644631301/200000000000 : ℚ)⟩, ⟨(6105939561831/10000000000000 : ℚ),(763242445229/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(620074486769/2000000000000 : ℚ),(1550186216923/5000000000000 : ℚ)⟩, ⟨(753813204601/1000000000000 : ℚ),(7538132046011/10000000000000 : ℚ)⟩, ⟨(8509283239571/10000000000000 : ℚ),(2127320809893/2500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-3192459806299/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (153854472035231/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-384187027293811/1350000000000000 : ℚ), (-648237641299337/537500000000000 : ℚ), (-392195464291143/312400000000000 : ℚ)]
            pairSlope := ![(38273966895067/42187500000000 : ℚ), (22798876984863/10498046875000 : ℚ), (4258575160273/1906738281250 : ℚ)]
            pairLower := ![(13/32 : ℚ), (105/124 : ℚ), (853/1024 : ℚ)]
            pairUpper := ![(407/628 : ℚ), (145/161 : ℚ), (211/224 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228032843307/400000000000 : ℚ),(1425205270669/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(699338509251/1000000000000 : ℚ),(6993385092511/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(6329376616579/10000000000000 : ℚ),(316468830829/500000000000 : ℚ)⟩, ⟨(151260302163/250000000000 : ℚ),(6050412086521/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1516930241217/5000000000000 : ℚ),(606772096487/2000000000000 : ℚ)⟩, ⟨(7498784051587/10000000000000 : ℚ),(1874696012897/2500000000000 : ℚ)⟩, ⟨(2120970901669/2500000000000 : ℚ),(8483883606677/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-176293668343803/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (357105729036339/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19566188851501/110000000000000 : ℚ), (-151856632204623/124375000000000 : ℚ), (-6146477665806827/5850000000000000 : ℚ)]
            pairSlope := ![(972995298541/1375000000000 : ℚ), (2184163659205227/995000000000000 : ℚ), (183068750133731/91406250000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (62/73 : ℚ), (349/448 : ℚ)]
            pairUpper := ![(47/80 : ℚ), (35/38 : ℚ), (79/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5185107892463/10000000000000 : ℚ),(324069243279/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1653267264057/2500000000000 : ℚ),(6613069056229/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(6434070856091/10000000000000 : ℚ),(1608517714023/2500000000000 : ℚ)⟩, ⟨(5095396858613/10000000000000 : ℚ),(2547698429307/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(475719821453/2000000000000 : ℚ),(1189299553633/5000000000000 : ℚ)⟩, ⟨(2002202584103/2500000000000 : ℚ),(8008810336413/10000000000000 : ℚ)⟩, ⟨(1868228273529/2500000000000 : ℚ),(7472913094117/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-14342787565321/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (143728692763601/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1548823091567/8800000000000 : ℚ), (-2485977670439903/1990000000000000 : ℚ), (-1254369418295581/1170000000000000 : ℚ)]
            pairSlope := ![(1908009778811/2750000000000 : ℚ), (442232167939221/199000000000000 : ℚ), (3696829206301/1828125000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (62/73 : ℚ), (349/448 : ℚ)]
            pairUpper := ![(47/80 : ℚ), (35/38 : ℚ), (79/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(512242413047/1000000000000 : ℚ),(5122424130471/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1306624479669/2000000000000 : ℚ),(3266561199173/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3190871280381/5000000000000 : ℚ),(6381742560763/10000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(115808823443/500000000000 : ℚ),(2316176468861/10000000000000 : ℚ)⟩, ⟨(7975946482677/10000000000000 : ℚ),(3987973241339/5000000000000 : ℚ)⟩, ⟨(3716354694083/5000000000000 : ℚ),(7432709388167/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-200287121003917/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (386980042381587/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-507653858070939/1637125000000000 : ℚ), (-151856632204623/124375000000000 : ℚ), (-23291781351901463/19230000000000000 : ℚ)]
            pairSlope := ![(397835783059991/409281250000000 : ℚ), (2184163659205227/995000000000000 : ℚ), (41065124605967/18779296875000 : ℚ)]
            pairLower := ![(4163/10048 : ℚ), (62/73 : ℚ), (1495/1792 : ℚ)]
            pairUpper := ![(27/40 : ℚ), (35/38 : ℚ), (41/44 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(736349709573/1250000000000 : ℚ),(1178159535317/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358314854057/500000000000 : ℚ),(7166297081141/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(231591345981/2500000000000 : ℚ),(37054615357/400000000000 : ℚ)⟩, ⟨(6434070856091/10000000000000 : ℚ),(1608517714023/2500000000000 : ℚ)⟩, ⟨(3065410284539/5000000000000 : ℚ),(6130820569079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3460351263287/10000000000000 : ℚ),(432543907911/1250000000000 : ℚ)⟩, ⟨(2002202584103/2500000000000 : ℚ),(8008810336413/10000000000000 : ℚ)⟩, ⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-16333381391199/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (156121046511441/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10141158949215439/32742500000000000 : ℚ), (-2485977670439903/1990000000000000 : ℚ), (-2978556593505347/2403750000000000 : ℚ)]
            pairSlope := ![(98382999862639/102320312500000 : ℚ), (442232167939221/199000000000000 : ℚ), (166275453104761/75117187500000 : ℚ)]
            pairLower := ![(4163/10048 : ℚ), (62/73 : ℚ), (1495/1792 : ℚ)]
            pairUpper := ![(27/40 : ℚ), (35/38 : ℚ), (41/44 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1166670099371/2000000000000 : ℚ),(729168812107/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1419282241013/2000000000000 : ℚ),(3548205602533/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(886438596311/10000000000000 : ℚ),(110804824539/1250000000000 : ℚ)⟩, ⟨(3190871280381/5000000000000 : ℚ),(6381742560763/10000000000000 : ℚ)⟩, ⟨(3037762170541/5000000000000 : ℚ),(6075524341083/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3393011841219/10000000000000 : ℚ),(169650592061/500000000000 : ℚ)⟩, ⟨(7975946482677/10000000000000 : ℚ),(3987973241339/5000000000000 : ℚ)⟩, ⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-164876573412711/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (342364398495669/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-106105373406431/610000000000000 : ℚ), (-27452059311872581/24710000000000000 : ℚ), (-2797523960463327/2680000000000000 : ℚ)]
            pairSlope := ![(26498898505531/38125000000000 : ℚ), (255696824943279/123550000000000 : ℚ), (1670623911663/837500000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (241/296 : ℚ), (497/640 : ℚ)]
            pairUpper := ![(199/344 : ℚ), (275/307 : ℚ), (803/896 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193972439309/400000000000 : ℚ),(2424655491363/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6340081453623/10000000000000 : ℚ),(792510181703/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(252607548511/500000000000 : ℚ),(5052150970221/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1140684435517/5000000000000 : ℚ),(456273774207/2000000000000 : ℚ)⟩, ⟨(1857225629397/2500000000000 : ℚ),(7428902517589/10000000000000 : ℚ)⟩, ⟨(743875655831/1000000000000 : ℚ),(7438756558311/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-66986506911587/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (137624824518841/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20986846456469/122000000000000 : ℚ), (-21029394004717093/18532500000000000 : ℚ), (-71356177507073/67000000000000 : ℚ)]
            pairSlope := ![(25966480075079/38125000000000 : ℚ), (19380877122973663/9266250000000000 : ℚ), (2108255423281/1046875000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (241/296 : ℚ), (497/640 : ℚ)]
            pairUpper := ![(199/344 : ℚ), (275/307 : ℚ), (803/896 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4784750493683/10000000000000 : ℚ),(1196187623421/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1251134768353/2000000000000 : ℚ),(3127836920883/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(249433709179/500000000000 : ℚ),(4988674183581/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8671021793/39062500000 : ℚ),(2219781579009/10000000000000 : ℚ)⟩, ⟨(1477625479031/2000000000000 : ℚ),(1847031848789/2500000000000 : ℚ)⟩, ⟨(1849527238261/2500000000000 : ℚ),(1479621790609/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-187083234204723/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (74142989943579/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-34208449157412973/118590000000000000 : ℚ), (-27452059311872581/24710000000000000 : ℚ), (-21259346313196863/17630000000000000 : ℚ)]
            pairSlope := ![(1720786003292663/1852968750000000 : ℚ), (255696824943279/123550000000000 : ℚ), (15018153801161/6886718750000 : ℚ)]
            pairLower := ![(439/1088 : ℚ), (241/296 : ℚ), (2131/2560 : ℚ)]
            pairUpper := ![(113/172 : ℚ), (275/307 : ℚ), (417/448 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5502448064843/10000000000000 : ℚ),(1375612016211/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3432545830721/5000000000000 : ℚ),(6865091661443/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(862494207771/10000000000000 : ℚ),(215623551943/2500000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(1218870043911/2000000000000 : ℚ),(1523587554889/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(201031914259/625000000000 : ℚ),(643302125629/2000000000000 : ℚ)⟩, ⟨(1857225629397/2500000000000 : ℚ),(7428902517589/10000000000000 : ℚ)⟩, ⟨(4119900381289/5000000000000 : ℚ),(8239800762579/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-76186753634457/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (149370385434941/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5687077099530681/19765000000000000 : ℚ), (-21029394004717093/18532500000000000 : ℚ), (-265212597038441/215000000000000 : ℚ)]
            pairSlope := ![(566627891358943/617656250000000 : ℚ), (19380877122973663/9266250000000000 : ℚ), (92690047891/41992187500 : ℚ)]
            pairLower := ![(439/1088 : ℚ), (241/296 : ℚ), (2131/2560 : ℚ)]
            pairUpper := ![(113/172 : ℚ), (275/307 : ℚ), (417/448 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85029858967/156250000000 : ℚ),(5441910973889/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1357912594863/2000000000000 : ℚ),(1697390743579/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(412114573611/5000000000000 : ℚ),(824229147223/10000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(6038715677813/10000000000000 : ℚ),(3019357838907/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3149651409981/10000000000000 : ℚ),(1574825704991/5000000000000 : ℚ)⟩, ⟨(1477625479031/2000000000000 : ℚ),(1847031848789/2500000000000 : ℚ)⟩, ⟨(1642062217109/2000000000000 : ℚ),(4105155542773/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (5/16 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (3/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-118538726059219/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (278140026358413/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4479436544153/130937500000000 : ℚ), (-39954823966867/47000000000000 : ℚ), (-145482761644768577/160870000000000000 : ℚ)]
          pairSlope := ![(9913318458069/32734375000000 : ℚ), (8238109601043/4700000000000 : ℚ), (57542619886809/31419921875000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (18/25 : ℚ), (433/608 : ℚ)]
          pairUpper := ![(603/1472 : ℚ), (269/324 : ℚ), (4493/5120 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3486433119387/10000000000000 : ℚ),(871608279847/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5150741228859/10000000000000 : ℚ),(257537061443/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(4119056417157/10000000000000 : ℚ),(2059528208579/5000000000000 : ℚ)⟩, ⟨(499905217071/1250000000000 : ℚ),(3999241736569/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(898474293237/10000000000000 : ℚ),(449237146619/5000000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(7027800677979/10000000000000 : ℚ),(351390033899/500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-9573372335679/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (111126591254987/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1106378774469/33520000000000 : ℚ), (-7715938210170607/8930000000000000 : ℚ), (-148058291356649487/160870000000000000 : ℚ)]
          pairSlope := ![(19007557013153/65468750000000 : ℚ), (31484255433039/17860000000000 : ℚ), (28976015911931/15709960937500 : ℚ)]
          pairLower := ![(1/8 : ℚ), (18/25 : ℚ), (433/608 : ℚ)]
          pairUpper := ![(603/1472 : ℚ), (269/324 : ℚ), (4493/5120 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(683812309691/2000000000000 : ℚ),(427382693557/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157850271669/312500000000 : ℚ),(5051208693409/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(202597634139/500000000000 : ℚ),(4051952682781/10000000000000 : ℚ)⟩, ⟨(1965969954459/5000000000000 : ℚ),(3931939908919/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(859263038531/10000000000000 : ℚ),(214815759633/2500000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(872755855877/1250000000000 : ℚ),(6982046847017/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-140096646245327/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (308996904790647/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16657206625372241/179280000000000000 : ℚ), (-39954823966867/47000000000000 : ℚ), (-1115471805689711/1020156250000000 : ℚ)]
          pairSlope := ![(558302001796967/1120500000000000 : ℚ), (8238109601043/4700000000000 : ℚ), (26216059801451/12751953125000 : ℚ)]
          pairLower := ![(599/2720 : ℚ), (18/25 : ℚ), (1907/2432 : ℚ)]
          pairUpper := ![(373/736 : ℚ), (269/324 : ℚ), (2351/2560 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4120489595449/10000000000000 : ℚ),(82409791909/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(572216490353/1000000000000 : ℚ),(5722164903531/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(33631510647/2000000000000 : ℚ),(42039388309/2500000000000 : ℚ)⟩, ⟨(4119056417157/10000000000000 : ℚ),(2059528208579/5000000000000 : ℚ)⟩, ⟨(5186151872503/10000000000000 : ℚ),(648268984063/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(399009977693/2500000000000 : ℚ),(1596039910773/10000000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(7945737114761/10000000000000 : ℚ),(3972868557381/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-56747440759741/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (123837584620651/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1631100549145787/17928000000000000 : ℚ), (-7715938210170607/8930000000000000 : ℚ), (-36451091917207139/32645000000000000 : ℚ)]
          pairSlope := ![(10844845128409/22410000000000 : ℚ), (31484255433039/17860000000000 : ℚ), (52981479793443/25503906250000 : ℚ)]
          pairLower := ![(599/2720 : ℚ), (18/25 : ℚ), (1907/2432 : ℚ)]
          pairUpper := ![(373/736 : ℚ), (269/324 : ℚ), (2351/2560 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2026694312847/5000000000000 : ℚ),(810677725139/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70362263989/125000000000 : ℚ),(5628981119121/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(155904724259/10000000000000 : ℚ),(7795236213/500000000000 : ℚ)⟩, ⟨(202597634139/500000000000 : ℚ),(4051952682781/10000000000000 : ℚ)⟩, ⟨(5123474590837/10000000000000 : ℚ),(2561737295419/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1542713564209/10000000000000 : ℚ),(154271356421/1000000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(3955986763667/5000000000000 : ℚ),(1582394705467/2000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-23214623642831/40000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (2195866023399/1600000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-6360405297/142250000000 : ℚ), (-22053139487329323/29710000000000000 : ℚ), (-3617152467583187/3793750000000000 : ℚ)]
        pairSlope := ![(17197145498813/44453125000000 : ℚ), (748065508931337/464218750000000 : ℚ), (112773328087581/59277343750000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (103/152 : ℚ), (17/24 : ℚ)]
        pairUpper := ![(765/1568 : ℚ), (130/163 : ℚ), (4457/4864 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3413915241591/10000000000000 : ℚ),(426739405199/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(635377900289/1250000000000 : ℚ),(5083023202313/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1748448414499/5000000000000 : ℚ),(3496896828999/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(1440295213379/10000000000000 : ℚ),(72014760669/500000000000 : ℚ)⟩, ⟨(2714629246183/5000000000000 : ℚ),(5429258492367/10000000000000 : ℚ)⟩, ⟨(7898279224833/10000000000000 : ℚ),(3949139612417/5000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-46852989031167/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (109622904595061/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-49443825569203/1138000000000000 : ℚ), (-4471889283970011/5942000000000000 : ℚ), (-29482161681081349/30350000000000000 : ℚ)]
        pairSlope := ![(66477341143941/177812500000000 : ℚ), (6004097888862733/3713750000000000 : ℚ), (227424205798893/118554687500000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (103/152 : ℚ), (17/24 : ℚ)]
        pairUpper := ![(765/1568 : ℚ), (130/163 : ℚ), (4457/4864 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3346642073653/10000000000000 : ℚ),(1673321036827/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199314371991/400000000000 : ℚ),(77857176559/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(685902675249/2000000000000 : ℚ),(1714756688123/5000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1389527947729/10000000000000 : ℚ),(138952794773/1000000000000 : ℚ)⟩, ⟨(2684097645317/5000000000000 : ℚ),(1073639058127/2000000000000 : ℚ)⟩, ⟨(7863844850517/10000000000000 : ℚ),(3931922425259/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-162559395034279/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (339326939723967/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-57140237933801/341250000000000 : ℚ), (-32497620992945089/32582500000000000 : ℚ), (-2202469928927783/1918906250000000 : ℚ)]
            pairSlope := ![(7190300334383/10664062500000 : ℚ), (31482753971747931/16291250000000000 : ℚ), (6350246786653/2998291015625 : ℚ)]
            pairLower := ![(5/16 : ℚ), (247/313 : ℚ), (3907/4864 : ℚ)]
            pairUpper := ![(613/1088 : ℚ), (553/648 : ℚ), (4759/5120 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4781158677477/10000000000000 : ℚ),(2390579338739/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(628383221711/1000000000000 : ℚ),(6283832217111/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(5276088387331/10000000000000 : ℚ),(1319022096833/2500000000000 : ℚ)⟩, ⟨(5534706318687/10000000000000 : ℚ),(172959572459/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(2124443882979/10000000000000 : ℚ),(106222194149/500000000000 : ℚ)⟩, ⟨(3258932332579/5000000000000 : ℚ),(6517864665159/10000000000000 : ℚ)⟩, ⟨(8208494439383/10000000000000 : ℚ),(1026061804923/1250000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-66027768791331/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (27273613759909/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45167849338991/273000000000000 : ℚ), (-8281469311916217/8145625000000000 : ℚ), (-72034894944109969/61405000000000000 : ℚ)]
            pairSlope := ![(14077699994339/21328125000000 : ℚ), (31752608505030261/16291250000000000 : ℚ), (1284463346988/599658203125 : ℚ)]
            pairLower := ![(5/16 : ℚ), (247/313 : ℚ), (3907/4864 : ℚ)]
            pairUpper := ![(613/1088 : ℚ), (553/648 : ℚ), (4759/5120 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4716269199379/10000000000000 : ℚ),(235813459969/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6198548581797/10000000000000 : ℚ),(3099274290899/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5213983988999/10000000000000 : ℚ),(5213983989/10000000000 : ℚ)⟩, ⟨(5474406890701/10000000000000 : ℚ),(2737203445351/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2064366689383/10000000000000 : ℚ),(258045836173/1250000000000 : ℚ)⟩, ⟨(1616601039109/2500000000000 : ℚ),(6466404156437/10000000000000 : ℚ)⟩, ⟨(8178540252781/10000000000000 : ℚ),(4089270126391/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-36708836396329/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (366283872204651/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-42372537063751/153750000000000 : ℚ), (-403410323655923/371750000000000 : ℚ), (-3448995200436033/2830000000000000 : ℚ)]
            pairSlope := ![(8596843886213/9609375000000 : ℚ), (15147435418104393/7435000000000000 : ℚ), (60713133893/27636718750 : ℚ)]
            pairLower := ![(13/32 : ℚ), (256/313 : ℚ), (425/512 : ℚ)]
            pairUpper := ![(43/68 : ℚ), (71/81 : ℚ), (301/320 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674794786697/1250000000000 : ℚ),(5398358293577/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847879333807/1250000000000 : ℚ),(6783034670457/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(232454622223/400000000000 : ℚ),(726420694447/1250000000000 : ℚ)⟩, ⟨(1512032844937/2500000000000 : ℚ),(6048131379749/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2901287492471/10000000000000 : ℚ),(362660936559/1250000000000 : ℚ)⟩, ⟨(7006288082937/10000000000000 : ℚ),(3503144041469/5000000000000 : ℚ)⟩, ⟨(2119164183867/2500000000000 : ℚ),(8476656735469/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-74719098736489/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (147532805526557/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-112587829290147/410000000000000 : ℚ), (-8236976434326087/7435000000000000 : ℚ), (-3528936626706481/2830000000000000 : ℚ)]
            pairSlope := ![(11309238285011/12812500000000 : ℚ), (3825237541616937/1858750000000000 : ℚ), (153667457541/69091796875 : ℚ)]
            pairLower := ![(13/32 : ℚ), (256/313 : ℚ), (425/512 : ℚ)]
            pairUpper := ![(43/68 : ℚ), (71/81 : ℚ), (301/320 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(667134810147/1250000000000 : ℚ),(5337078481177/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6706036614843/10000000000000 : ℚ),(1676509153711/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(5753246426093/10000000000000 : ℚ),(2876623213047/5000000000000 : ℚ)⟩, ⟨(1498018489123/2500000000000 : ℚ),(5992073956493/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(708889839351/2500000000000 : ℚ),(567111871481/2000000000000 : ℚ)⟩, ⟨(278411165501/400000000000 : ℚ),(3480139568763/5000000000000 : ℚ)⟩, ⟨(2112688319287/2500000000000 : ℚ),(8450753277149/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-5993488928519/8000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (322354890183141/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-368249680844243/2292500000000000 : ℚ), (-31908466774494319/35450000000000000 : ℚ), (-35018965326957/30781250000000 : ℚ)]
            pairSlope := ![(18697007272157/28656250000000 : ℚ), (2007481708150693/1107812500000000 : ℚ), (1621070943243/769531250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (239/316 : ℚ), (307/384 : ℚ)]
            pairUpper := ![(2137/3904 : ℚ), (269/326 : ℚ), (475/512 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4406977153321/10000000000000 : ℚ),(2203488576661/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5969535003391/10000000000000 : ℚ),(23318496107/39062500000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(147017566951/312500000000 : ℚ),(4704562142433/10000000000000 : ℚ)⟩, ⟨(1092972673007/2000000000000 : ℚ),(1366215841259/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(491287522467/2500000000000 : ℚ),(1965150089869/10000000000000 : ℚ)⟩, ⟨(743966960213/1250000000000 : ℚ),(1190347136341/2000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-60768546608277/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (129352015098163/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-145407226916633/917000000000000 : ℚ), (-6492767701888973/7090000000000000 : ℚ), (-1145162743878971/985000000000000 : ℚ)]
            pairSlope := ![(91418056197109/143281250000000 : ℚ), (3233396874227253/1772500000000000 : ℚ), (8196068624259/3847656250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (239/316 : ℚ), (307/384 : ℚ)]
            pairUpper := ![(2137/3904 : ℚ), (269/326 : ℚ), (475/512 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2170305236009/5000000000000 : ℚ),(4340610472019/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1469909262479/2500000000000 : ℚ),(5879637049917/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(4639324498599/10000000000000 : ℚ),(23196622493/50000000000 : ℚ)⟩, ⟨(1080810763897/2000000000000 : ℚ),(2702026909743/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(953411674509/5000000000000 : ℚ),(1906823349019/10000000000000 : ℚ)⟩, ⟨(1473704394261/2500000000000 : ℚ),(1178963515409/2000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-1374126741307/1600000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (351303162347403/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1109264281267669/4150000000000000 : ℚ), (-16230197126590489/16277500000000000 : ℚ), (-9913986076078521/8195000000000000 : ℚ)]
            pairSlope := ![(113372466922293/129687500000000 : ℚ), (15724441527719501/8138750000000000 : ℚ), (140013775022523/64023437500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (499/632 : ℚ), (635/768 : ℚ)]
            pairUpper := ![(151/244 : ℚ), (139/163 : ℚ), (571/608 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5051936548921/10000000000000 : ℚ),(2525968274461/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(813201764693/1250000000000 : ℚ),(1301122823509/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2641833032637/5000000000000 : ℚ),(211346642611/400000000000 : ℚ)⟩, ⟨(2992152804843/5000000000000 : ℚ),(5984305609687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(684266431807/2500000000000 : ℚ),(2737065727229/10000000000000 : ℚ)⟩, ⟨(6504792222587/10000000000000 : ℚ),(1626198055647/2500000000000 : ℚ)⟩, ⟨(67525501021/80000000000 : ℚ),(4220343813813/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-69838419497669/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (141325151475343/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1104541042124057/4150000000000000 : ℚ), (-1654385419176569/1627750000000000 : ℚ), (-136139888896677/110000000000000 : ℚ)]
            pairSlope := ![(111774060261369/129687500000000 : ℚ), (7929551984431937/4069375000000000 : ℚ), (475616491347/214843750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (499/632 : ℚ), (635/768 : ℚ)]
            pairUpper := ![(151/244 : ℚ), (139/163 : ℚ), (571/608 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2494229267773/5000000000000 : ℚ),(4988458535547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3211935260803/5000000000000 : ℚ),(6423870521607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(5221611247693/10000000000000 : ℚ),(2610805623847/5000000000000 : ℚ)⟩, ⟨(2963837535161/5000000000000 : ℚ),(5927675070323/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(83505408387/312500000000 : ℚ),(534434613677/2000000000000 : ℚ)⟩, ⟨(1290638999851/2000000000000 : ℚ),(806649374907/1250000000000 : ℚ)⟩, ⟨(6573618331/7812500000 : ℚ),(8414231463681/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-153373816458269/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (327124717626447/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33113621139397/192500000000000 : ℚ), (-26816537234777/27600000000000 : ℚ), (-3717451061985439/3469375000000000 : ℚ)]
            pairSlope := ![(41441334960439/60156250000000 : ℚ), (39353611056679/20700000000000 : ℚ), (27529517494467/13552246093750 : ℚ)]
            pairLower := ![(5/16 : ℚ), (39/50 : ℚ), (941/1216 : ℚ)]
            pairUpper := ![(845/1472 : ℚ), (105/124 : ℚ), (1877/2048 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(281937162607/625000000000 : ℚ),(4510994601713/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605786514123/1000000000000 : ℚ),(6057865141231/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1997171969/3906250000 : ℚ),(5112760240641/10000000000000 : ℚ)⟩, ⟨(5004622578607/10000000000000 : ℚ),(312788911163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(279300710297/1250000000000 : ℚ),(2234405682377/10000000000000 : ℚ)⟩, ⟨(6382231565049/10000000000000 : ℚ),(127644631301/200000000000 : ℚ)⟩, ⟨(7902466525393/10000000000000 : ℚ),(3951233262697/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-62229738839783/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (131322734418821/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5952669538773/35000000000000 : ℚ), (-1979841154359/2000000000000 : ℚ), (-60717426538413119/55510000000000000 : ℚ)]
            pairSlope := ![(1845313238487/2734375000000 : ℚ), (574955490331/300000000000 : ℚ), (55617048668523/27104492187500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (39/50 : ℚ), (941/1216 : ℚ)]
            pairUpper := ![(845/1472 : ℚ), (105/124 : ℚ), (1877/2048 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4444981345697/10000000000000 : ℚ),(2222490672849/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1193843040171/2000000000000 : ℚ),(746151900107/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(504963697681/1000000000000 : ℚ),(5049636976811/10000000000000 : ℚ)⟩, ⟨(2470439016567/5000000000000 : ℚ),(988175606627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2173248918167/10000000000000 : ℚ),(271656114771/1250000000000 : ℚ)⟩, ⟨(6329376616579/10000000000000 : ℚ),(316468830829/500000000000 : ℚ)⟩, ⟨(7868091120951/10000000000000 : ℚ),(983511390119/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-175051446796053/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (355519329852051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-24319426612919/86500000000000 : ℚ), (-92916882941/87500000000 : ℚ), (-2877088747137/2500000000000 : ℚ)]
            pairSlope := ![(1534541232253/1689453125000 : ℚ), (949683353621/472500000000 : ℚ), (165726952243/78125000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (81/100 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(59/92 : ℚ), (27/31 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1287142991147/2500000000000 : ℚ),(5148571964589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1645922823389/2500000000000 : ℚ),(6583691293557/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(5661213725959/10000000000000 : ℚ),(141530343149/250000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3013514584067/10000000000000 : ℚ),(753378646017/2500000000000 : ℚ)⟩, ⟨(6886611601599/10000000000000 : ℚ),(4304132251/6250000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-71199294385629/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (143071459025297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-484856095970759/1730000000000000 : ℚ), (-75858169512357/70000000000000 : ℚ), (-2940739175239/2500000000000 : ℚ)]
            pairSlope := ![(48472574804119/54062500000000 : ℚ), (1278570328433/630000000000 : ℚ), (41903831539/19531250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (81/100 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(59/92 : ℚ), (27/31 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2542831942343/5000000000000 : ℚ),(5085663884687/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6503248137513/10000000000000 : ℚ),(3251624068757/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2800940003329/5000000000000 : ℚ),(5601880006659/10000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(736828669277/2500000000000 : ℚ),(2947314677109/10000000000000 : ℚ)⟩, ⟨(1709801532737/2500000000000 : ℚ),(6839206130949/10000000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-141750713462969/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (311288929065459/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-317229717379891/1922500000000000 : ℚ), (-2841256303929/3250000000000 : ℚ), (-4711917836903927/4430000000000000 : ℚ)]
            pairSlope := ![(80079740692553/120156250000000 : ℚ), (7228878829447/4062500000000 : ℚ), (8748797987379/4326171875000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (227/304 : ℚ), (37/48 : ℚ)]
            pairUpper := ![(1749/3136 : ℚ), (256/313 : ℚ), (937/1024 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2084569315631/5000000000000 : ℚ),(4169138631263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1441152449377/2500000000000 : ℚ),(5764609797509/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3229513957/15625000000 : ℚ),(2066888932481/10000000000000 : ℚ)⟩, ⟨(232454622223/400000000000 : ℚ),(726420694447/1250000000000 : ℚ)⟩, ⟨(7868410558171/10000000000000 : ℚ),(1967102639543/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-57429917599093/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (124783285824901/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25067723204601/153800000000000 : ℚ), (-463154584693981/521000000000000 : ℚ), (-4809373542376831/4430000000000000 : ℚ)]
            pairSlope := ![(3134532689757/4806250000000 : ℚ), (291488403873851/162812500000000 : ℚ), (4418163918897/2163085937500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (227/304 : ℚ), (37/48 : ℚ)]
            pairUpper := ![(1749/3136 : ℚ), (256/313 : ℚ), (937/1024 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2051068485681/5000000000000 : ℚ),(4102136971363/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1134393507499/2000000000000 : ℚ),(708995942187/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1003709031187/5000000000000 : ℚ),(16059344499/80000000000 : ℚ)⟩, ⟨(5753246426093/10000000000000 : ℚ),(2876623213047/5000000000000 : ℚ)⟩, ⟨(979194594141/1250000000000 : ℚ),(7833556753129/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-164218084204169/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (68300567854803/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-473013716009121/1735000000000000 : ℚ), (-1275277776393717/1310000000000000 : ℚ), (-5272957280497247/4610000000000000 : ℚ)]
            pairSlope := ![(48110275901219/54218750000000 : ℚ), (194795136721373/102343750000000 : ℚ), (152230079457831/72031250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (25/32 : ℚ), (77/96 : ℚ)]
            pairUpper := ![(123/196 : ℚ), (265/313 : ℚ), (1129/1216 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2414971826531/5000000000000 : ℚ),(4829943653063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3162063326611/5000000000000 : ℚ),(6324126653223/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(110261177079/200000000000 : ℚ),(5513058853951/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2842185426377/10000000000000 : ℚ),(1421092713189/5000000000000 : ℚ)⟩, ⟨(797451283283/1250000000000 : ℚ),(1275922053253/2000000000000 : ℚ)⟩, ⟨(8183762002333/10000000000000 : ℚ),(4091881001167/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-66714029886641/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (137268318917323/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-942407487033721/3470000000000000 : ℚ), (-1299350663992839/1310000000000000 : ℚ), (-2694508941651187/2305000000000000 : ℚ)]
            pairSlope := ![(94909388571081/108437500000000 : ℚ), (392754494542477/204687500000000 : ℚ), (76974022166127/36015625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (25/32 : ℚ), (77/96 : ℚ)]
            pairUpper := ![(123/196 : ℚ), (265/313 : ℚ), (1129/1216 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1191321962261/2500000000000 : ℚ),(953057569809/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194983407553/312500000000 : ℚ),(6239469041697/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(5452599549717/10000000000000 : ℚ),(2726299774859/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(694184430531/2500000000000 : ℚ),(22213901777/80000000000 : ℚ)⟩, ⟨(3163364447897/5000000000000 : ℚ),(1265345779159/2000000000000 : ℚ)⟩, ⟨(8153442432739/10000000000000 : ℚ),(407672121637/500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-194010766160303/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (379299750761403/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-457469914746279/1985000000000000 : ℚ), (-12665255483583229/12170000000000000 : ℚ), (-290288558349811/215000000000000 : ℚ)]
          pairSlope := ![(52097243347617/62031250000000 : ℚ), (18934231346013/9507812500000 : ℚ), (491218293857/209960937500 : ℚ)]
          pairLower := ![(211/624 : ℚ), (24/31 : ℚ), (449/512 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (287/320 : ℚ), (123/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5706199004713/10000000000000 : ℚ),(2853099502357/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(439004341159/625000000000 : ℚ),(1404813891709/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(535259318941/10000000000000 : ℚ),(267629659471/5000000000000 : ℚ)⟩, ⟨(2505323335521/5000000000000 : ℚ),(5010646671043/10000000000000 : ℚ)⟩, ⟨(7015138117849/10000000000000 : ℚ),(140302762357/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-79061100483593/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (152932357771281/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-909869796456921/3970000000000000 : ℚ), (-1615176914062961/1521250000000000 : ℚ), (-297568483555719/215000000000000 : ℚ)]
          pairSlope := ![(51344792633199/62031250000000 : ℚ), (119465517997/59423828125 : ℚ), (124556518373/52490234375 : ℚ)]
          pairLower := ![(211/624 : ℚ), (24/31 : ℚ), (449/512 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (287/320 : ℚ), (123/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(705902682889/1250000000000 : ℚ),(5647221463113/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1390294161557/2000000000000 : ℚ),(3475735403893/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(253506520719/5000000000000 : ℚ),(507013041439/10000000000000 : ℚ)⟩, ⟨(989387119947/2000000000000 : ℚ),(618366949967/1250000000000 : ℚ)⟩, ⟨(6969233973957/10000000000000 : ℚ),(3484616986979/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-8884809492497/8000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (413029471199427/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-45122336137803/110000000000000 : ℚ), (-12665255483583229/12170000000000000 : ℚ), (-480141258899/307617187500 : ℚ)]
          pairSlope := ![(74696944742979/63593750000000 : ℚ), (18934231346013/9507812500000 : ℚ), (787758446399/307617187500 : ℚ)]
          pairLower := ![(185/416 : ℚ), (24/31 : ℚ), (961/1024 : ℚ)]
          pairUpper := ![(37/48 : ℚ), (287/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3266474078123/5000000000000 : ℚ),(6532948156247/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76486939111/100000000000 : ℚ),(7648693911101/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17523937679/156250000000 : ℚ),(1121532011457/10000000000000 : ℚ)⟩, ⟨(2505323335521/5000000000000 : ℚ),(5010646671043/10000000000000 : ℚ)⟩, ⟨(8424483107201/10000000000000 : ℚ),(4212241553601/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-90743044052021/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (166949859850411/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4119974469327/10000000000000 : ℚ), (-1615176914062961/1521250000000000 : ℚ), (-328995580471/205078125000 : ℚ)]
          pairSlope := ![(13512132914787/11562500000000 : ℚ), (119465517997/59423828125 : ℚ), (534073705471/205078125000 : ℚ)]
          pairLower := ![(185/416 : ℚ), (24/31 : ℚ), (961/1024 : ℚ)]
          pairUpper := ![(37/48 : ℚ), (287/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3240823001857/5000000000000 : ℚ),(1296329200743/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18971574983/25000000000 : ℚ),(7588629993201/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1076999728667/10000000000000 : ℚ),(269249932167/2500000000000 : ℚ)⟩, ⟨(989387119947/2000000000000 : ℚ),(618366949967/1250000000000 : ℚ)⟩, ⟨(4198889441793/5000000000000 : ℚ),(8397778883587/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-232420333225623/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (3399898182543/1600000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-649301884605657/1412500000000000 : ℚ), (-5211671199877049/4195000000000000 : ℚ), (-6267233883793101/4385000000000000 : ℚ)]
            pairSlope := ![(108242802378341/88281250000000 : ℚ), (93085247357767/41950000000000 : ℚ), (124521357767191/51386718750000 : ℚ)]
            pairLower := ![(1139/2272 : ℚ), (263/307 : ℚ), (3243/3584 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (37/40 : ℚ), (171/176 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6835892153693/10000000000000 : ℚ),(3417946076847/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1967533670453/2500000000000 : ℚ),(7870134681813/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1549928171253/10000000000000 : ℚ),(774964085627/5000000000000 : ℚ)⟩, ⟨(6585775272617/10000000000000 : ℚ),(3292887636309/5000000000000 : ℚ)⟩, ⟨(3817096707381/5000000000000 : ℚ),(7634193414763/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩, ⟨(1850270781049/2000000000000 : ℚ),(4625676952623/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-95030691626693/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (171927559022659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-522405437214183/1130000000000000 : ℚ), (-2133626900921529/1678000000000000 : ℚ), (-12862114977448489/8770000000000000 : ℚ)]
            pairSlope := ![(5388922249483/4414062500000 : ℚ), (117831875289371/52437500000000 : ℚ), (31606710586913/12846679687500 : ℚ)]
            pairLower := ![(1139/2272 : ℚ), (263/307 : ℚ), (3243/3584 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (37/40 : ℚ), (171/176 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3393953272381/5000000000000 : ℚ),(6787906544763/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1953722261621/2500000000000 : ℚ),(1562977809297/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9358308531/62500000000 : ℚ),(1497329364961/10000000000000 : ℚ)⟩, ⟨(1633758215401/2500000000000 : ℚ),(1307006572321/2000000000000 : ℚ)⟩, ⟨(6076900047/8000000000 : ℚ),(7596125058751/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩, ⟨(4619016051113/5000000000000 : ℚ),(9238032102227/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-256417670606431/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (90422108203959/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21583485194280897/32390000000000000 : ℚ), (-5211671199877049/4195000000000000 : ℚ), (-662701074941/416259765625 : ℚ)]
            pairSlope := ![(775903072845813/506093750000000 : ℚ), (93085247357767/41950000000000 : ℚ), (1078960840566/416259765625 : ℚ)]
            pairLower := ![(2707/4544 : ℚ), (263/307 : ℚ), (6827/7168 : ℚ)]
            pairUpper := ![(5/6 : ℚ), (37/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1508339238861/2000000000000 : ℚ),(3770848097153/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2093104356573/2500000000000 : ℚ),(8372417426293/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(493929329083/2000000000000 : ℚ),(308705830677/1250000000000 : ℚ)⟩, ⟨(6585775272617/10000000000000 : ℚ),(3292887636309/5000000000000 : ℚ)⟩, ⟨(1753380379299/2000000000000 : ℚ),(547931368531/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-21006706754759/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (183233324713637/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-21850286132199647/32390000000000000 : ℚ), (-2133626900921529/1678000000000000 : ℚ), (-43607881503/26640625000 : ℚ)]
            pairSlope := ![(155507392798077/101218750000000 : ℚ), (117831875289371/52437500000000 : ℚ), (70248506503/26640625000 : ℚ)]
            pairLower := ![(2707/4544 : ℚ), (263/307 : ℚ), (6827/7168 : ℚ)]
            pairUpper := ![(5/6 : ℚ), (37/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1500479053911/2000000000000 : ℚ),(1875598817389/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8328787486983/10000000000000 : ℚ),(1041098435873/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2406508034281/10000000000000 : ℚ),(1203254017141/5000000000000 : ℚ)⟩, ⟨(1633758215401/2500000000000 : ℚ),(1307006572321/2000000000000 : ℚ)⟩, ⟨(4372781191937/5000000000000 : ℚ),(69964499071/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-216618184227333/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (406557847791207/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-195489128759627263/474490000000000000 : ℚ), (-8838734720035031/7790000000000000 : ℚ), (-34551001870541/24250000000000 : ℚ)]
            pairSlope := ![(16985342336165853/14827812500000000 : ℚ), (102088847974323/48687500000000 : ℚ), (1431872180326/592041015625 : ℚ)]
            pairLower := ![(599/1248 : ℚ), (51/62 : ℚ), (925/1024 : ℚ)]
            pairUpper := ![(907/1256 : ℚ), (145/161 : ℚ), (435/448 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1592780766377/2500000000000 : ℚ),(6371123065509/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752884903317/1000000000000 : ℚ),(7528849033171/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1378075589789/10000000000000 : ℚ),(137807558979/1000000000000 : ℚ)⟩, ⟨(590176501777/1000000000000 : ℚ),(5901765017771/10000000000000 : ℚ)⟩, ⟨(7599286103719/10000000000000 : ℚ),(189982152593/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(41520985093/100000000000 : ℚ),(4152098509301/10000000000000 : ℚ)⟩, ⟨(753813204601/1000000000000 : ℚ),(7538132046011/10000000000000 : ℚ)⟩, ⟨(9235711452663/10000000000000 : ℚ),(1154463931583/1250000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-88454187983739/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (32851532629201/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1226320842035879/2965562500000000 : ℚ), (-282226569720709/243437500000000 : ℚ), (-709042675486331/485000000000000 : ℚ)]
            pairSlope := ![(16878944826141489/14827812500000000 : ℚ), (4128484972702083/1947500000000000 : ℚ), (11629611412643/4736328125000 : ℚ)]
            pairLower := ![(599/1248 : ℚ), (51/62 : ℚ), (925/1024 : ℚ)]
            pairUpper := ![(907/1256 : ℚ), (145/161 : ℚ), (435/448 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6318156284551/10000000000000 : ℚ),(789769535569/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7466257415727/10000000000000 : ℚ),(466641088483/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33210365901/250000000000 : ℚ),(1328414636041/10000000000000 : ℚ)⟩, ⟨(5844412193161/10000000000000 : ℚ),(2922206096581/5000000000000 : ℚ)⟩, ⟨(1890187526717/2500000000000 : ℚ),(7560750106869/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4085060859483/10000000000000 : ℚ),(1021265214871/2500000000000 : ℚ)⟩, ⟨(7498784051587/10000000000000 : ℚ),(1874696012897/2500000000000 : ℚ)⟩, ⟨(9222123165817/10000000000000 : ℚ),(4611061582909/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-238911121840623/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (86484385872873/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-44170645825170219/75917500000000000 : ℚ), (-8838734720035031/7790000000000000 : ℚ), (-256252086281/161132812500 : ℚ)]
            pairSlope := ![(1672004003897929/1186210937500000 : ℚ), (102088847974323/48687500000000 : ℚ), (417384898781/161132812500 : ℚ)]
            pairLower := ![(469/832 : ℚ), (51/62 : ℚ), (1949/2048 : ℚ)]
            pairUpper := ![(125/157 : ℚ), (145/161 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7026797701193/10000000000000 : ℚ),(3513398850597/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8007813506747/10000000000000 : ℚ),(2001953376687/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(425464853499/2000000000000 : ℚ),(265915533437/1250000000000 : ℚ)⟩, ⟨(590176501777/1000000000000 : ℚ),(5901765017771/10000000000000 : ℚ)⟩, ⟨(1093480662957/1250000000000 : ℚ),(8747845303657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5404157200171/10000000000000 : ℚ),(1351039300043/2500000000000 : ℚ)⟩, ⟨(753813204601/1000000000000 : ℚ),(7538132046011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-97734447280901/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (175024484088377/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-89212223379281881/151835000000000000 : ℚ), (-282226569720709/243437500000000 : ℚ), (-158080207343/96679687500 : ℚ)]
            pairSlope := ![(6685704312416337/4744843750000000 : ℚ), (4128484972702083/1947500000000000 : ℚ), (254759894843/96679687500 : ℚ)]
            pairLower := ![(469/832 : ℚ), (51/62 : ℚ), (1949/2048 : ℚ)]
            pairUpper := ![(125/157 : ℚ), (145/161 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3490515974317/5000000000000 : ℚ),(1396206389727/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7955658367653/10000000000000 : ℚ),(3977829183827/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(258402185907/1250000000000 : ℚ),(2067217487257/10000000000000 : ℚ)⟩, ⟨(5844412193161/10000000000000 : ℚ),(2922206096581/5000000000000 : ℚ)⟩, ⟨(1090775065723/1250000000000 : ℚ),(1745240105157/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5342917787313/10000000000000 : ℚ),(2671458893657/5000000000000 : ℚ)⟩, ⟨(7498784051587/10000000000000 : ℚ),(1874696012897/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-187007851788327/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (370620892342989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4407377061945071/17235000000000000 : ℚ), (-14580138249778421/14390000000000000 : ℚ), (-6482319878021/5000000000000 : ℚ)]
          pairSlope := ![(59942524909/67324218750 : ℚ), (1762005295135837/899375000000000 : ℚ), (2174888849103/953125000000 : ℚ)]
          pairLower := ![(97/272 : ℚ), (113/148 : ℚ), (549/640 : ℚ)]
          pairUpper := ![(431/640 : ℚ), (271/304 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5500230934949/10000000000000 : ℚ),(110004618699/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6863349858203/10000000000000 : ℚ),(1715837464551/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(1652339971471/2500000000000 : ℚ),(1321871977177/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(7332607009107/10000000000000 : ℚ),(1833151752277/2500000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-76155486940467/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (149331372846887/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-24391937994889/95750000000000 : ℚ), (-3716964489335883/3597500000000000 : ℚ), (-82999941491/62500000000 : ℚ)]
          pairSlope := ![(105194680783/119687500000 : ℚ), (888969669343017/449687500000000 : ℚ), (137769865097/59570312500 : ℚ)]
          pairLower := ![(97/272 : ℚ), (113/148 : ℚ), (549/640 : ℚ)]
          pairUpper := ![(431/640 : ℚ), (271/304 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5439677638603/10000000000000 : ℚ),(1359919409651/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3393894837429/5000000000000 : ℚ),(6787789674859/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(6558869935407/10000000000000 : ℚ),(409929370963/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(1458119743933/2000000000000 : ℚ),(3645299359833/5000000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-8782329941809/8000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (410023485897561/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4036580323056861/8740000000000000 : ℚ), (-14580138249778421/14390000000000000 : ℚ), (-273632936761/177734375000 : ℚ)]
          pairSlope := ![(68669438225737/54625000000000 : ℚ), (1762005295135837/899375000000000 : ℚ), (451367311761/177734375000 : ℚ)]
          pairLower := ![(257/544 : ℚ), (113/148 : ℚ), (1189/1280 : ℚ)]
          pairUpper := ![(127/160 : ℚ), (271/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3228797772723/5000000000000 : ℚ),(6457595545447/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7593027516621/10000000000000 : ℚ),(3796513758311/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52815621559/400000000000 : ℚ),(41262204343/312500000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(1638906150591/2000000000000 : ℚ),(2048632688239/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(7332607009107/10000000000000 : ℚ),(1833151752277/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-89677123574511/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (165699213835529/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4062399226196019/8740000000000000 : ℚ), (-3716964489335883/3597500000000000 : ℚ), (-1124692397623/710937500000 : ℚ)]
          pairSlope := ![(68449186032991/54625000000000 : ℚ), (888969669343017/449687500000000 : ℚ), (1835629897623/710937500000 : ℚ)]
          pairLower := ![(257/544 : ℚ), (113/148 : ℚ), (1189/1280 : ℚ)]
          pairUpper := ![(127/160 : ℚ), (271/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6405508826749/10000000000000 : ℚ),(25622035307/40000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7531782447069/10000000000000 : ℚ),(753178244707/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1271800861963/10000000000000 : ℚ),(317950215491/2500000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(1020546262797/1250000000000 : ℚ),(8164370102377/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(1458119743933/2000000000000 : ℚ),(3645299359833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-226239349903237/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (417835653774723/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15116905244039159/30945000000000000 : ℚ), (-151856632204623/124375000000000 : ℚ), (-5217505666995533/3765000000000000 : ℚ)]
            pairSlope := ![(24588614314129/19340625000000 : ℚ), (2184163659205227/995000000000000 : ℚ), (13986041479487/5882812500000 : ℚ)]
            pairLower := ![(2593/5024 : ℚ), (62/73 : ℚ), (797/896 : ℚ)]
            pairUpper := ![(61/80 : ℚ), (35/38 : ℚ), (85/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1663524631641/2500000000000 : ℚ),(1330819705313/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1934424323031/2500000000000 : ℚ),(61901578337/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1676612857437/10000000000000 : ℚ),(838306428719/5000000000000 : ℚ)⟩, ⟨(6434070856091/10000000000000 : ℚ),(1608517714023/2500000000000 : ℚ)⟩, ⟨(7289635980567/10000000000000 : ℚ),(911204497571/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4808920413377/10000000000000 : ℚ),(2404460206689/5000000000000 : ℚ)⟩, ⟨(2002202584103/2500000000000 : ℚ),(8008810336413/10000000000000 : ℚ)⟩, ⟨(9106005003877/10000000000000 : ℚ),(4553002501939/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-92457285238343/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (168950036914791/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10146293753978511/20630000000000000 : ℚ), (-2485977670439903/1990000000000000 : ℚ), (-10701764842615397/7530000000000000 : ℚ)]
            pairSlope := ![(16338935713953/12893750000000 : ℚ), (442232167939221/199000000000000 : ℚ), (35480470238983/14707031250000 : ℚ)]
            pairLower := ![(2593/5024 : ℚ), (62/73 : ℚ), (797/896 : ℚ)]
            pairUpper := ![(61/80 : ℚ), (35/38 : ℚ), (85/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6604091802737/10000000000000 : ℚ),(3302045901369/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(767954713249/1000000000000 : ℚ),(7679547132491/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(405518288513/2500000000000 : ℚ),(1622073154053/10000000000000 : ℚ)⟩, ⟨(3190871280381/5000000000000 : ℚ),(6381742560763/10000000000000 : ℚ)⟩, ⟨(3623542517887/5000000000000 : ℚ),(289883401431/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2372081390461/5000000000000 : ℚ),(4744162780923/10000000000000 : ℚ)⟩, ⟨(7975946482677/10000000000000 : ℚ),(3987973241339/5000000000000 : ℚ)⟩, ⟨(909022634689/1000000000000 : ℚ),(9090226346891/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-254213224101593/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (449659362178593/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-41882563009228869/58295000000000000 : ℚ), (-151856632204623/124375000000000 : ℚ), (-253760452867/161132812500 : ℚ)]
            pairSlope := ![(292175383941381/182171875000000 : ℚ), (2184163659205227/995000000000000 : ℚ), (414893265367/161132812500 : ℚ)]
            pairLower := ![(6209/10048 : ℚ), (62/73 : ℚ), (1693/1792 : ℚ)]
            pairUpper := ![(17/20 : ℚ), (35/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3738429766199/5000000000000 : ℚ),(7476859532399/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8327025225529/10000000000000 : ℚ),(832702522553/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2726110718447/10000000000000 : ℚ),(170381919903/625000000000 : ℚ)⟩, ⟨(6434070856091/10000000000000 : ℚ),(1608517714023/2500000000000 : ℚ)⟩, ⟨(1715501760891/2000000000000 : ℚ),(1072188600557/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(2002202584103/2500000000000 : ℚ),(8008810336413/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-104113902248591/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (7288430544593/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10614197845991553/14573750000000000 : ℚ), (-2485977670439903/1990000000000000 : ℚ), (-63238588631/39062500000 : ℚ)]
            pairSlope := ![(18323006232833/11385742187500 : ℚ), (442232167939221/199000000000000 : ℚ), (102301088631/39062500000 : ℚ)]
            pairLower := ![(6209/10048 : ℚ), (62/73 : ℚ), (1693/1792 : ℚ)]
            pairUpper := ![(17/20 : ℚ), (35/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7436707303469/10000000000000 : ℚ),(743670730347/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8282307437037/10000000000000 : ℚ),(4141153718519/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2661280133703/10000000000000 : ℚ),(332660016713/1250000000000 : ℚ)⟩, ⟨(3190871280381/5000000000000 : ℚ),(6381742560763/10000000000000 : ℚ)⟩, ⟨(2138292579483/2500000000000 : ℚ),(8553170317933/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(7975946482677/10000000000000 : ℚ),(3987973241339/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-42216970299889/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (399987730090197/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12382132786900873/28185000000000000 : ℚ), (-27452059311872581/24710000000000000 : ℚ), (-9551313054990163/6910000000000000 : ℚ)]
            pairSlope := ![(209708572199747/176156250000000 : ℚ), (255696824943279/123550000000000 : ℚ), (400442578179/168701171875 : ℚ)]
            pairLower := ![(269/544 : ℚ), (241/296 : ℚ), (1137/1280 : ℚ)]
            pairUpper := ![(253/344 : ℚ), (275/307 : ℚ), (865/896 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1552094496319/2500000000000 : ℚ),(6208377985277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1481436037371/2000000000000 : ℚ),(925897523357/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1493530606211/10000000000000 : ℚ),(373382651553/2500000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(3631251598751/5000000000000 : ℚ),(7262503197503/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4362320923581/10000000000000 : ℚ),(2181160461791/5000000000000 : ℚ)⟩, ⟨(1857225629397/2500000000000 : ℚ),(7428902517589/10000000000000 : ℚ)⟩, ⟨(4546548920303/5000000000000 : ℚ),(9093097840607/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-86153405283817/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (161525781999263/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24884023510824529/56370000000000000 : ℚ), (-21029394004717093/18532500000000000 : ℚ), (-4897509708734333/3455000000000000 : ℚ)]
            pairSlope := ![(10431226555139/8807812500000 : ℚ), (19380877122973663/9266250000000000 : ℚ), (1300243742007/539843750000 : ℚ)]
            pairLower := ![(269/544 : ℚ), (241/296 : ℚ), (1137/1280 : ℚ)]
            pairUpper := ![(253/344 : ℚ), (275/307 : ℚ), (865/896 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(769226832891/1250000000000 : ℚ),(6153814663129/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3671040499983/5000000000000 : ℚ),(7342080999967/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(720927845341/5000000000000 : ℚ),(1441855690683/10000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(7219612053763/10000000000000 : ℚ),(1804903013441/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2147908222241/5000000000000 : ℚ),(4295816444483/10000000000000 : ℚ)⟩, ⟨(1477625479031/2000000000000 : ℚ),(1847031848789/2500000000000 : ℚ)⟩, ⟨(9077103113773/10000000000000 : ℚ),(4538551556887/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-236938491165749/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (430170448103793/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-641719125211421/1018000000000000 : ℚ), (-27452059311872581/24710000000000000 : ℚ), (-878936508739/558593750000 : ℚ)]
            pairSlope := ![(205872079356003/139179687500000 : ℚ), (255696824943279/123550000000000 : ℚ), (1437530258739/558593750000 : ℚ)]
            pairLower := ![(637/1088 : ℚ), (241/296 : ℚ), (2417/2560 : ℚ)]
            pairUpper := ![(35/43 : ℚ), (275/307 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1742194787983/2500000000000 : ℚ),(6968779151933/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7966119409329/10000000000000 : ℚ),(796611940933/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1178279859159/5000000000000 : ℚ),(2356559718319/10000000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(428123487063/500000000000 : ℚ),(8562469741261/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2868064368237/5000000000000 : ℚ),(229445149459/400000000000 : ℚ)⟩, ⟨(1857225629397/2500000000000 : ℚ),(7428902517589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-96912596992733/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (174086457283013/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-973453387495613/1527000000000000 : ℚ), (-21029394004717093/18532500000000000 : ℚ), (-225877446271/139648437500 : ℚ)]
            pairSlope := ![(494605113836303/334031250000000 : ℚ), (19380877122973663/9266250000000000 : ℚ), (365525883771/139648437500 : ℚ)]
            pairLower := ![(637/1088 : ℚ), (241/296 : ℚ), (2417/2560 : ℚ)]
            pairUpper := ![(35/43 : ℚ), (275/307 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3461164178311/5000000000000 : ℚ),(6922328356623/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7913020785591/10000000000000 : ℚ),(989127598199/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(35848748821/156250000000 : ℚ),(458863984909/2000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(1707579292983/2000000000000 : ℚ),(2134474116229/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5677391838609/10000000000000 : ℚ),(567739183861/1000000000000 : ℚ)⟩, ⟨(1477625479031/2000000000000 : ℚ),(1847031848789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-158367483982531/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (333790926112593/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-199706888419139/1206500000000000 : ℚ), (-28863340731424319/35930000000000000 : ℚ), (-891425137970327/666500000000000 : ℚ)]
          pairSlope := ![(258349730404507/377031250000000 : ℚ), (7619150508614343/4491250000000000 : ℚ), (6055758058611/2603515625000 : ℚ)]
          pairLower := ![(109/368 : ℚ), (109/158 : ℚ), (335/384 : ℚ)]
          pairUpper := ![(637/1088 : ℚ), (269/324 : ℚ), (4911/5120 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(931573435191/2000000000000 : ℚ),(1164466793989/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6181313446529/10000000000000 : ℚ),(618131344653/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(374336722887/10000000000000 : ℚ),(46792090361/1250000000000 : ℚ)⟩, ⟨(7340191751/20000000000 : ℚ),(3670095875501/10000000000000 : ℚ)⟩, ⟨(6917141712219/10000000000000 : ℚ),(345857085611/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1178279859159/5000000000000 : ℚ),(2356559718319/10000000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(2233931932939/2500000000000 : ℚ),(8935727731757/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-64294000956847/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (134078383148303/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11844799009934837/72390000000000000 : ℚ), (-14654197643968119/17965000000000000 : ℚ), (-4568118999241563/3332500000000000 : ℚ)]
          pairSlope := ![(189838098918043/282773437500000 : ℚ), (7655848721756847/4491250000000000 : ℚ), (6141112926231/2603515625000 : ℚ)]
          pairLower := ![(109/368 : ℚ), (109/158 : ℚ), (335/384 : ℚ)]
          pairUpper := ![(637/1088 : ℚ), (269/324 : ℚ), (4911/5120 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4592428639773/10000000000000 : ℚ),(2296214319887/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3047235980643/5000000000000 : ℚ),(6094471961287/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(88060546563/2500000000000 : ℚ),(352242186253/10000000000000 : ℚ)⟩, ⟨(3602598635669/10000000000000 : ℚ),(360259863567/1000000000000 : ℚ)⟩, ⟨(1374017765471/2000000000000 : ℚ),(1717522206839/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(35848748821/156250000000 : ℚ),(458863984909/2000000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(1114640808679/1250000000000 : ℚ),(8917126469433/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-181672749430643/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (363927957343299/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-161554886843431/576093750000000 : ℚ), (-28863340731424319/35930000000000000 : ℚ), (-2977830852161/1914062500000 : ℚ)]
          pairSlope := ![(1070492579021329/1152187500000000 : ℚ), (7619150508614343/4491250000000000 : ℚ), (4891893352161/1914062500000 : ℚ)]
          pairLower := ![(281/736 : ℚ), (109/158 : ℚ), (719/768 : ℚ)]
          pairUpper := ![(23/34 : ℚ), (269/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5343316159723/10000000000000 : ℚ),(1335829039931/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1684851654367/2500000000000 : ℚ),(6739406617469/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(92863912677/1250000000000 : ℚ),(742911301417/10000000000000 : ℚ)⟩, ⟨(7340191751/20000000000 : ℚ),(3670095875501/10000000000000 : ℚ)⟩, ⟨(2092342220653/2500000000000 : ℚ),(8369368882613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-14788644314197/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (146556066913069/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-107429866708711/384062500000000 : ℚ), (-14654197643968119/17965000000000000 : ℚ), (-3060461418929/1914062500000 : ℚ)]
          pairSlope := ![(70520422492319/76812500000000 : ℚ), (7655848721756847/4491250000000000 : ℚ), (4974523918929/1914062500000 : ℚ)]
          pairLower := ![(281/736 : ℚ), (109/158 : ℚ), (719/768 : ℚ)]
          pairUpper := ![(23/34 : ℚ), (269/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132041467091/250000000000 : ℚ),(5281658683641/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6661639405139/10000000000000 : ℚ),(333081970257/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(88499008137/1250000000000 : ℚ),(707992065097/10000000000000 : ℚ)⟩, ⟨(3602598635669/10000000000000 : ℚ),(360259863567/1000000000000 : ℚ)⟩, ⟨(2085456340089/2500000000000 : ℚ),(8341825360357/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-153022427119093/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (326652632532909/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16546140807883/89375000000000 : ℚ), (-5290363592542679/6830000000000000 : ℚ), (-7705630788917341/5990000000000000 : ℚ)]
          pairSlope := ![(8165031747061/11171875000000 : ℚ), (354116840796677/213437500000000 : ℚ), (1660542602079/731201171875 : ℚ)]
          pairLower := ![(5/16 : ℚ), (103/152 : ℚ), (41/48 : ℚ)]
          pairUpper := ![(889/1472 : ℚ), (51/62 : ℚ), (1949/2048 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1125164905287/2500000000000 : ℚ),(4500659621149/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6049122824683/10000000000000 : ℚ),(1512280706171/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1748448414499/5000000000000 : ℚ),(3496896828999/10000000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(102504671681/400000000000 : ℚ),(1281308396013/5000000000000 : ℚ)⟩, ⟨(590176501777/1000000000000 : ℚ),(5901765017771/10000000000000 : ℚ)⟩, ⟨(1093480662957/1250000000000 : ℚ),(8747845303657/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-62084529334783/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (131127648128763/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-78659275630447/429000000000000 : ℚ), (-536841428643677/683000000000000 : ℚ), (-789195098333121/599000000000000 : ℚ)]
          pairSlope := ![(12021203329199/16757812500000 : ℚ), (355593850790881/213437500000000 : ℚ), (269244640293/116992187500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (103/152 : ℚ), (41/48 : ℚ)]
          pairUpper := ![(889/1472 : ℚ), (51/62 : ℚ), (1949/2048 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4434609238197/10000000000000 : ℚ),(2217304619099/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745043455277/1250000000000 : ℚ),(5960347642217/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(685902675249/2000000000000 : ℚ),(1714756688123/5000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2498810747301/10000000000000 : ℚ),(1249405373651/5000000000000 : ℚ)⟩, ⟨(5844412193161/10000000000000 : ℚ),(2922206096581/5000000000000 : ℚ)⟩, ⟨(1090775065723/1250000000000 : ℚ),(1745240105157/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-179715848349373/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (361454813466039/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-43305007997789/135625000000000 : ℚ), (-5290363592542679/6830000000000000 : ℚ), (-3358948451587/2187500000000 : ℚ)]
          pairSlope := ![(16990668825673/16953125000000 : ℚ), (354116840796677/213437500000000 : ℚ), (5546448451587/2187500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (103/152 : ℚ), (89/96 : ℚ)]
          pairUpper := ![(129/184 : ℚ), (51/62 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82590003837/156250000000 : ℚ),(5285760245569/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3346803828389/5000000000000 : ℚ),(6693607656779/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1748448414499/5000000000000 : ℚ),(3496896828999/10000000000000 : ℚ)⟩, ⟨(815118384947/1000000000000 : ℚ),(8151183849471/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(590176501777/1000000000000 : ℚ),(5901765017771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-2925282732933/3200000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (145530926412773/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11172121505469/35000000000000 : ℚ), (-536841428643677/683000000000000 : ℚ), (-1725672300503/1093750000000 : ℚ)]
          pairSlope := ![(217099407571/218750000000 : ℚ), (355593850790881/213437500000000 : ℚ), (2819422300503/1093750000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (103/152 : ℚ), (89/96 : ℚ)]
          pairUpper := ![(129/184 : ℚ), (51/62 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104474383319/200000000000 : ℚ),(5223719165951/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6615042109671/10000000000000 : ℚ),(826880263709/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(685902675249/2000000000000 : ℚ),(1714756688123/5000000000000 : ℚ)⟩, ⟨(8120385132997/10000000000000 : ℚ),(4060192566499/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(5844412193161/10000000000000 : ℚ),(2922206096581/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-40302022832431/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (77693233056507/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-601850966797853/1607500000000000 : ℚ), (-2292429344366153/2216000000000000 : ℚ), (-47437840677801837/33410000000000000 : ℚ)]
            pairSlope := ![(43377532771753/40187500000000 : ℚ), (21932876441349459/11080000000000000 : ℚ), (6299269675047/2610156250000 : ℚ)]
            pairLower := ![(1257/2720 : ℚ), (247/313 : ℚ), (8771/9728 : ℚ)]
            pairUpper := ![(95/136 : ℚ), (71/81 : ℚ), (621/640 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5926768063591/10000000000000 : ℚ),(740846007949/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3596908937801/5000000000000 : ℚ),(7193817875603/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(622069936503/5000000000000 : ℚ),(1244139873007/10000000000000 : ℚ)⟩, ⟨(5276088387331/10000000000000 : ℚ),(1319022096833/2500000000000 : ℚ)⟩, ⟨(7560821454617/10000000000000 : ℚ),(3780410727309/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(759151889563/2000000000000 : ℚ),(474469930977/1250000000000 : ℚ)⟩, ⟨(7006288082937/10000000000000 : ℚ),(3503144041469/5000000000000 : ℚ)⟩, ⟨(4609262000341/5000000000000 : ℚ),(9218524000683/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-82174844770099/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (156738268281419/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-603017845395633/1607500000000000 : ℚ), (-11691969258467841/11080000000000000 : ℚ), (-9734402209112457/6682000000000000 : ℚ)]
            pairSlope := ![(43031044963357/40187500000000 : ℚ), (22136910450289839/11080000000000000 : ℚ), (31974526943831/13050781250000 : ℚ)]
            pairLower := ![(1257/2720 : ℚ), (247/313 : ℚ), (8771/9728 : ℚ)]
            pairUpper := ![(95/136 : ℚ), (71/81 : ℚ), (621/640 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5869631769291/10000000000000 : ℚ),(1467407942323/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222639585627/312500000000 : ℚ),(1424893348013/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(598518435277/5000000000000 : ℚ),(239407374111/2000000000000 : ℚ)⟩, ⟨(5213983988999/10000000000000 : ℚ),(5213983989/10000000000 : ℚ)⟩, ⟨(7521773645709/10000000000000 : ℚ),(752177364571/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(149130992383/400000000000 : ℚ),(466034351197/1250000000000 : ℚ)⟩, ⟨(278411165501/400000000000 : ℚ),(3480139568763/5000000000000 : ℚ)⟩, ⟨(4602321742429/5000000000000 : ℚ),(9204643484859/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-222176811558433/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (413095704494589/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6395956819393709/12390000000000000 : ℚ), (-2292429344366153/2216000000000000 : ℚ), (-989656504503/623046875000 : ℚ)]
            pairSlope := ![(50676606059/38718750000 : ℚ), (21932876441349459/11080000000000000 : ℚ), (1612703379503/623046875000 : ℚ)]
            pairLower := ![(2921/5440 : ℚ), (247/313 : ℚ), (18499/19456 : ℚ)]
            pairUpper := ![(13/17 : ℚ), (71/81 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3267306052329/5000000000000 : ℚ),(6534612104659/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7649920453603/10000000000000 : ℚ),(1912480113401/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(466399615067/2500000000000 : ℚ),(1865598460269/10000000000000 : ℚ)⟩, ⟨(5276088387331/10000000000000 : ℚ),(1319022096833/2500000000000 : ℚ)⟩, ⟨(2181703280361/2500000000000 : ℚ),(1745362624289/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1211643821817/2500000000000 : ℚ),(4846575287269/10000000000000 : ℚ)⟩, ⟨(7006288082937/10000000000000 : ℚ),(3503144041469/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-90766584457721/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (166977419362897/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3222464917774147/6195000000000000 : ℚ), (-11691969258467841/11080000000000000 : ℚ), (-346874601037/212402343750 : ℚ)]
            pairSlope := ![(505497835277/387187500000 : ℚ), (22136910450289839/11080000000000000 : ℚ), (559276944787/212402343750 : ℚ)]
            pairLower := ![(2921/5440 : ℚ), (247/313 : ℚ), (18499/19456 : ℚ)]
            pairUpper := ![(13/17 : ℚ), (71/81 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(405207966329/625000000000 : ℚ),(1296665492253/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7589882698313/10000000000000 : ℚ),(3794941349157/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1808484569153/10000000000000 : ℚ),(904242284577/5000000000000 : ℚ)⟩, ⟨(5213983988999/10000000000000 : ℚ),(5213983989/10000000000 : ℚ)⟩, ⟨(8704832338387/10000000000000 : ℚ),(2176208084597/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4782001247253/10000000000000 : ℚ),(2391000623627/5000000000000 : ℚ)⟩, ⟨(278411165501/400000000000 : ℚ),(3480139568763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-187083234204723/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (74142989943579/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-35728551828123749/103830000000000000 : ℚ), (-5845500383891703/6208750000000000 : ℚ), (-14413026847748479/10190000000000000 : ℚ)]
            pairSlope := ![(1661617064536129/1622343750000000 : ℚ), (4636312548431187/2483500000000000 : ℚ), (95835456518433/39804687500000 : ℚ)]
            pairLower := ![(329/736 : ℚ), (239/316 : ℚ), (691/768 : ℚ)]
            pairUpper := ![(331/488 : ℚ), (139/163 : ℚ), (1179/1216 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5502448064843/10000000000000 : ℚ),(1375612016211/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3432545830721/5000000000000 : ℚ),(6865091661443/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(568628771147/5000000000000 : ℚ),(227451508459/2000000000000 : ℚ)⟩, ⟨(147017566951/312500000000 : ℚ),(4704562142433/10000000000000 : ℚ)⟩, ⟨(7518226990837/10000000000000 : ℚ),(3759113495419/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(175296024979/500000000000 : ℚ),(3505920499581/10000000000000 : ℚ)⟩, ⟨(6504792222587/10000000000000 : ℚ),(1626198055647/2500000000000 : ℚ)⟩, ⟨(4599775394703/5000000000000 : ℚ),(9199550789407/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-76186753634457/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (149370385434941/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7148514423772279/20766000000000000 : ℚ), (-5952428538688699/6208750000000000 : ℚ), (-14786969801269323/10190000000000000 : ℚ)]
            pairSlope := ![(658328224113331/648937500000000 : ℚ), (1459825652309207/776093750000000 : ℚ), (24320926435041/9951171875000 : ℚ)]
            pairLower := ![(329/736 : ℚ), (239/316 : ℚ), (691/768 : ℚ)]
            pairUpper := ![(331/488 : ℚ), (139/163 : ℚ), (1179/1216 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85029858967/156250000000 : ℚ),(5441910973889/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1357912594863/2000000000000 : ℚ),(1697390743579/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1092382489489/10000000000000 : ℚ),(109238248949/1000000000000 : ℚ)⟩, ⟨(4639324498599/10000000000000 : ℚ),(23196622493/50000000000 : ℚ)⟩, ⟨(3739308351757/5000000000000 : ℚ),(1495723340703/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1719263632687/5000000000000 : ℚ),(27508218123/80000000000 : ℚ)⟩, ⟨(1290638999851/2000000000000 : ℚ),(806649374907/1250000000000 : ℚ)⟩, ⟨(4592674191583/5000000000000 : ℚ),(9185348383167/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-206200336382769/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (78826960536543/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-93115897763163953/200630000000000000 : ℚ), (-5845500383891703/6208750000000000 : ℚ), (-1192824769021/751953125000 : ℚ)]
            pairSlope := ![(3841277223453513/3134843750000000 : ℚ), (4636312548431187/2483500000000000 : ℚ), (1944777894021/751953125000 : ℚ)]
            pairLower := ![(757/1472 : ℚ), (239/316 : ℚ), (1459/1536 : ℚ)]
            pairUpper := ![(45/61 : ℚ), (139/163 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3032357887981/5000000000000 : ℚ),(6064715775963/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228087270071/312500000000 : ℚ),(7298792642273/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1660381124677/10000000000000 : ℚ),(830190562339/5000000000000 : ℚ)⟩, ⟨(147017566951/312500000000 : ℚ),(4704562142433/10000000000000 : ℚ)⟩, ⟨(1740696280797/2000000000000 : ℚ),(4351740701993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(274892727253/625000000000 : ℚ),(4398283636049/10000000000000 : ℚ)⟩, ⟨(6504792222587/10000000000000 : ℚ),(1626198055647/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-84123330700889/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (159093222132097/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-93646916531808513/200630000000000000 : ℚ), (-5952428538688699/6208750000000000 : ℚ), (-2452706765693/1503906250000 : ℚ)]
            pairSlope := ![(3824310593614177/3134843750000000 : ℚ), (1459825652309207/776093750000000 : ℚ), (3956613015693/1503906250000 : ℚ)]
            pairLower := ![(757/1472 : ℚ), (239/316 : ℚ), (1459/1536 : ℚ)]
            pairUpper := ![(45/61 : ℚ), (139/163 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187775291743/312500000000 : ℚ),(6008809335777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7231510096913/10000000000000 : ℚ),(3615755048457/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1606080063309/10000000000000 : ℚ),(160608006331/1000000000000 : ℚ)⟩, ⟨(4639324498599/10000000000000 : ℚ),(23196622493/50000000000 : ℚ)⟩, ⟨(542570562173/625000000000 : ℚ),(8681128994769/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(135371545849/312500000000 : ℚ),(4331889467169/10000000000000 : ℚ)⟩, ⟨(1290638999851/2000000000000 : ℚ),(806649374907/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-196585890006709/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (76492373122989/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-42328855621762941/105970000000000000 : ℚ), (-9491247343127/9400000000000 : ℚ), (-5223894444613371/3790000000000000 : ℚ)]
            pairSlope := ![(3716622673278489/3311562500000000 : ℚ), (54989392189729/28200000000000 : ℚ), (7016034473567/2960937500000 : ℚ)]
            pairLower := ![(929/1952 : ℚ), (39/50 : ℚ), (2157/2432 : ℚ)]
            pairUpper := ![(131/184 : ℚ), (27/31 : ℚ), (247/256 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1445484485343/2500000000000 : ℚ),(5781937941373/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7082627141017/10000000000000 : ℚ),(3541313570509/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1346935910639/10000000000000 : ℚ),(16836698883/125000000000 : ℚ)⟩, ⟨(1997171969/3906250000 : ℚ),(5112760240641/10000000000000 : ℚ)⟩, ⟨(361629420547/500000000000 : ℚ),(7232588410941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1997994923701/5000000000000 : ℚ),(3995989847403/10000000000000 : ℚ)⟩, ⟨(6886611601599/10000000000000 : ℚ),(4304132251/6250000000 : ℚ)⟩, ⟨(1815782654481/2000000000000 : ℚ),(4539456636203/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-80130050050229/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (154244970743743/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1698391130871943/4238800000000000 : ℚ), (-483863431207497/470000000000000 : ℚ), (-33480678647369/23687500000000 : ℚ)]
            pairSlope := ![(147642509435479/132462500000000 : ℚ), (27738321889139/14100000000000 : ℚ), (35593784891013/14804687500000 : ℚ)]
            pairLower := ![(929/1952 : ℚ), (39/50 : ℚ), (2157/2432 : ℚ)]
            pairUpper := ![(131/184 : ℚ), (27/31 : ℚ), (247/256 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2861787501793/5000000000000 : ℚ),(5723575003587/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3505567516903/5000000000000 : ℚ),(7011135033807/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1297847685099/10000000000000 : ℚ),(12978476851/100000000000 : ℚ)⟩, ⟨(504963697681/1000000000000 : ℚ),(5049636976811/10000000000000 : ℚ)⟩, ⟨(7189324389921/10000000000000 : ℚ),(3594662194961/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(491085445303/1250000000000 : ℚ),(157147342497/400000000000 : ℚ)⟩, ⟨(1709801532737/2500000000000 : ℚ),(6839206130949/10000000000000 : ℚ)⟩, ⟨(1132835186181/1250000000000 : ℚ),(9062681489449/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-44084421480267/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (411038497346949/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-56566847447692361/101005000000000000 : ℚ), (-9491247343127/9400000000000 : ℚ), (-8443170257281/5371093750000 : ℚ)]
            pairSlope := ![(867898102475927/631281250000000 : ℚ), (54989392189729/28200000000000 : ℚ), (13814264007281/5371093750000 : ℚ)]
            pairLower := ![(2177/3904 : ℚ), (39/50 : ℚ), (4589/4864 : ℚ)]
            pairUpper := ![(18/23 : ℚ), (27/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6483003158861/10000000000000 : ℚ),(3241501579431/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7611824024943/10000000000000 : ℚ),(475739001559/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(516513031093/2500000000000 : ℚ),(2066052124373/10000000000000 : ℚ)⟩, ⟨(1997171969/3906250000 : ℚ),(5112760240641/10000000000000 : ℚ)⟩, ⟨(8545866946601/10000000000000 : ℚ),(4272933473301/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5159060329917/10000000000000 : ℚ),(2579530164959/5000000000000 : ℚ)⟩, ⟨(6886611601599/10000000000000 : ℚ),(4304132251/6250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-18007301629847/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (166121481260691/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-114165526486973743/202010000000000000 : ℚ), (-483863431207497/470000000000000 : ℚ), (-17358146655393/10742187500000 : ℚ)]
            pairSlope := ![(4334745092395727/3156406250000000 : ℚ), (27738321889139/14100000000000 : ℚ), (28100334155393/10742187500000 : ℚ)]
            pairLower := ![(2177/3904 : ℚ), (39/50 : ℚ), (4589/4864 : ℚ)]
            pairUpper := ![(18/23 : ℚ), (27/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1286235830703/2000000000000 : ℚ),(1607794788379/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377548821047/500000000000 : ℚ),(7550976420941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(401318056879/2000000000000 : ℚ),(501647571099/2500000000000 : ℚ)⟩, ⟨(504963697681/1000000000000 : ℚ),(5049636976811/10000000000000 : ℚ)⟩, ⟨(2130258761113/2500000000000 : ℚ),(8521035044453/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(637027019013/1250000000000 : ℚ),(1019243230421/2000000000000 : ℚ)⟩, ⟨(1709801532737/2500000000000 : ℚ),(6839206130949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-182730481835383/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (73052123454189/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-665349461629817/1815000000000000 : ℚ), (-3486066706515819/3803600000000000 : ℚ), (-790054004320607/575000000000000 : ℚ)]
            pairSlope := ![(120716018350417/113437500000000 : ℚ), (10911843034751257/5943125000000000 : ℚ), (106237222533309/44921875000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (227/304 : ℚ), (85/96 : ℚ)]
            pairUpper := ![(271/392 : ℚ), (265/313 : ℚ), (2345/2432 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5374425936333/10000000000000 : ℚ),(2687212968167/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6764085505017/10000000000000 : ℚ),(3382042752509/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(147640224101/400000000000 : ℚ),(1845502801263/5000000000000 : ℚ)⟩, ⟨(797451283283/1250000000000 : ℚ),(1275922053253/2000000000000 : ℚ)⟩, ⟨(4531625904791/5000000000000 : ℚ),(9063251809583/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-14876345745567/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (29421710310201/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1332725025481111/3630000000000000 : ℚ), (-17740480463073277/19018000000000000 : ℚ), (-35222804425129/25000000000000 : ℚ)]
            pairSlope := ![(59850004512431/56718750000000 : ℚ), (10989198748031973/5943125000000000 : ℚ), (4686372391443/1953125000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (227/304 : ℚ), (85/96 : ℚ)]
            pairUpper := ![(271/392 : ℚ), (265/313 : ℚ), (2345/2432 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1062596124683/2000000000000 : ℚ),(664122577927/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6686752343227/10000000000000 : ℚ),(1671688085807/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1811752502793/5000000000000 : ℚ),(3623505005587/10000000000000 : ℚ)⟩, ⟨(3163364447897/5000000000000 : ℚ),(1265345779159/2000000000000 : ℚ)⟩, ⟨(4523379386483/5000000000000 : ℚ),(9046758772967/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-204649998323017/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (78453277551963/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3495146270240981/6950000000000000 : ℚ), (-3486066706515819/3803600000000000 : ℚ), (-674730109903/429687500000 : ℚ)]
            pairSlope := ![(139685465425653/108593750000000 : ℚ), (10911843034751257/5943125000000000 : ℚ), (1104417609903/429687500000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (227/304 : ℚ), (181/192 : ℚ)]
            pairUpper := ![(37/49 : ℚ), (265/313 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3009558798867/5000000000000 : ℚ),(1203823519547/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3632096182961/5000000000000 : ℚ),(7264192365923/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(1705488637359/2000000000000 : ℚ),(2131860796699/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1170995557819/2500000000000 : ℚ),(4683982231277/10000000000000 : ℚ)⟩, ⟨(797451283283/1250000000000 : ℚ),(1275922053253/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-83479173125387/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (158316905263627/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-704023509460843/1390000000000000 : ℚ), (-17740480463073277/19018000000000000 : ℚ), (-1387137494987/859375000000 : ℚ)]
            pairSlope := ![(13926269222187/10859375000000 : ℚ), (10989198748031973/5943125000000000 : ℚ), (2246512494987/859375000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (227/304 : ℚ), (181/192 : ℚ)]
            pairUpper := ![(37/49 : ℚ), (265/313 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5962798080383/10000000000000 : ℚ),(46584360003/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28110245963/39062500000 : ℚ),(7196222966529/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(8502325003341/10000000000000 : ℚ),(4251162501671/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2309327490287/5000000000000 : ℚ),(184746199223/400000000000 : ℚ)⟩, ⟨(3163364447897/5000000000000 : ℚ),(1265345779159/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![0,1/8,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1/4,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/8,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1/4,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/8,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1/4,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart018
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/8,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1/4,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart018.checkedPacket

#print axioms solution
