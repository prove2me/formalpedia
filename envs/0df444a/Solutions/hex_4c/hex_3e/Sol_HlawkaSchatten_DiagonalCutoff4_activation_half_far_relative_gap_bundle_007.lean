-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_007
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:27:09.497228+00:00
-- url     : https://prove2.me/submissions/6793ec29-0d65-4474-accc-84439bfbf0c2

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
namespace HlawkaHalfFarEta12CoverPart004
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (3/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (3/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-3566541578227/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (84392355606831/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-45838035719837/1170000000000000 : ℚ), (-242656345862561/3870000000000000 : ℚ), (-986658134494873/1103750000000000 : ℚ)]
            pairSlope := ![(-5811784315777/9140625000000 : ℚ), (101585536230871/241875000000000 : ℚ), (10190251128201/5518750000000 : ℚ)]
            pairLower := ![(-8/11 : ℚ), (13/77 : ℚ), (45/68 : ℚ)]
            pairUpper := ![(-1/16 : ℚ), (85/176 : ℚ), (179/192 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(524491408561/10000000000000 : ℚ),(262245704281/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(781410700063/5000000000000 : ℚ),(1562821400127/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩, ⟨(20514555057/2500000000000 : ℚ),(82058220229/10000000000000 : ℚ)⟩, ⟨(3280195457751/10000000000000 : ℚ),(410024432219/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(4137708299513/5000000000000 : ℚ),(8275416599027/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-6952770043909/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (32555433432731/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45195546552851/1170000000000000 : ℚ), (-236394646451267/3870000000000000 : ℚ), (-4017323082147103/4415000000000000 : ℚ)]
            pairSlope := ![(-11441708903867/18281250000000 : ℚ), (49133520498293/120937500000000 : ℚ), (256697240103873/137968750000000 : ℚ)]
            pairLower := ![(-8/11 : ℚ), (13/77 : ℚ), (45/68 : ℚ)]
            pairUpper := ![(-1/16 : ℚ), (85/176 : ℚ), (179/192 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(248313215853/5000000000000 : ℚ),(496626431707/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36994810719/250000000000 : ℚ),(1479792428761/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩, ⟨(7507489347/1000000000000 : ℚ),(75074893471/10000000000000 : ℚ)⟩, ⟨(3213178874277/10000000000000 : ℚ),(1606589437139/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(2061614523/2500000000 : ℚ),(8246458092001/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-1913852994863/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (57028223656359/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-223720466521437/2792500000000000 : ℚ), (-9272262312759/475000000000000 : ℚ), (-1300879221739131/1480000000000000 : ℚ)]
            pairSlope := ![(-12566642795861/17453125000000 : ℚ), (31651658102493/118750000000000 : ℚ), (16909545901747/9250000000000 : ℚ)]
            pairLower := ![(-3/4 : ℚ), (1/13 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(-203/1760 : ℚ), (9/22 : ℚ), (505/544 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(281448969831/10000000000000 : ℚ),(35181121229/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(528039107929/5000000000000 : ℚ),(1056078215859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(29332906591/10000000000000 : ℚ),(916653331/312500000000 : ℚ)⟩, ⟨(895186527089/10000000000000 : ℚ),(89518652709/1000000000000 : ℚ)⟩, ⟨(4090154338701/5000000000000 : ℚ),(8180308677403/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-3688186535401/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (21747229824947/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-885512532885963/11170000000000000 : ℚ), (-2227765422087/118750000000000 : ℚ), (-330946969075563/370000000000000 : ℚ)]
            pairSlope := ![(-24788564312721/34906250000000 : ℚ), (60590373572157/237500000000000 : ℚ), (133074376279/72265625000 : ℚ)]
            pairLower := ![(-3/4 : ℚ), (1/13 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(-203/1760 : ℚ), (9/22 : ℚ), (505/544 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32930236923/1250000000000 : ℚ),(52688379077/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247127611647/2500000000000 : ℚ),(988510446589/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13165103329/5000000000000 : ℚ),(26330206659/10000000000000 : ℚ)⟩, ⟨(34242425537/400000000000 : ℚ),(428030319213/5000000000000 : ℚ)⟩, ⟨(4074969101/5000000000 : ℚ),(8149938202001/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-26123502776531/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (107325912126447/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(5627930957261/1170000000000000 : ℚ), (-2411890613059907/51190000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(-32327058098197/73125000000000 : ℚ), (1240464288120277/3199375000000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (11/83 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(1/92 : ℚ), (85/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153667663391/2000000000000 : ℚ),(192084579239/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198751689123/1000000000000 : ℚ),(1987516891231/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(21341227961/5000000000000 : ℚ),(42682455923/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(12465591/2500000000000 : ℚ),(9972473/2000000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-10257525630531/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (41696115041427/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(458015695627/97500000000000 : ℚ), (-2343875445596819/51190000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(-21050884008373/48750000000000 : ℚ), (599242972611503/1599687500000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (11/83 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(1/92 : ℚ), (85/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(732680402179/10000000000000 : ℚ),(36634020109/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(473819489107/2500000000000 : ℚ),(1895277956429/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(19290129113/5000000000000 : ℚ),(38580258227/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(39772553/10000000000000 : ℚ),(19886277/5000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-23911776594083/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (101511323916687/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6135043079171/170625000000000 : ℚ), (-87532779628409/3925000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
            pairSlope := ![(-110263458913/426562500000 : ℚ), (297015137845283/981250000000000 : ℚ), (1995107619243/859375000000 : ℚ)]
            pairLower := ![(-55/106 : ℚ), (1/13 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (73/164 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(703287546883/10000000000000 : ℚ),(175821886721/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187983933179/1000000000000 : ℚ),(1879839331791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1700800698031/10000000000000 : ℚ),(106300043627/625000000000 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-9373711284361/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (39372593469363/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(31486573426127/910000000000000 : ℚ), (-1055465876419/49062500000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
            pairSlope := ![(-890545295313/3554687500000 : ℚ), (114178453230413/392500000000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
            pairLower := ![(-55/106 : ℚ), (1/13 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (73/164 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83693850753/1250000000000 : ℚ),(26782032241/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447415834879/2500000000000 : ℚ),(1789663339517/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(411477673159/2500000000000 : ℚ),(1645910692637/10000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-1230553594403/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (43183895596389/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2527840046304049/101150000000000000 : ℚ), (67068187395453/5945000000000000 : ℚ), (-98162268133233/175000000000000 : ℚ)]
          pairSlope := ![(-79863449365929/197558593750000 : ℚ), (273008049147373/1486250000000000 : ℚ), (1954586752737/1367187500000 : ℚ)]
          pairLower := ![(-18/29 : ℚ), (-1/17 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(31/512 : ℚ), (61/152 : ℚ), (83/96 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180963763881/10000000000000 : ℚ),(90481881941/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(799701770303/10000000000000 : ℚ),(12495340161/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(55181203109/200000000000 : ℚ),(2759060155451/10000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5148108349/10000000000000 : ℚ),(102962167/200000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(6751161857313/10000000000000 : ℚ),(3375580928657/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-470416807369/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (16333675242753/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1231592228556769/50575000000000000 : ℚ), (31929693656101/2972500000000000 : ℚ), (-99163228966201/175000000000000 : ℚ)]
          pairSlope := ![(-77997551020563/197558593750000 : ℚ), (16309990842901/92890625000000 : ℚ), (7823570912931/5468750000000 : ℚ)]
          pairLower := ![(-18/29 : ℚ), (-1/17 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(31/512 : ℚ), (61/152 : ℚ), (83/96 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16800600263/1000000000000 : ℚ),(168006002631/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(742439783761/10000000000000 : ℚ),(371219891881/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(107761812189/400000000000 : ℚ),(1347022652363/5000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2237289939/5000000000000 : ℚ),(4474579879/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(6702222835707/10000000000000 : ℚ),(1675555708927/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-4164318151439/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (93041145641997/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(555618523951363/8910000000000000 : ℚ), (67068187395453/5945000000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
          pairSlope := ![(-1315299567239/13921875000000 : ℚ), (273008049147373/1486250000000000 : ℚ), (1350244701001/625000000000 : ℚ)]
          pairLower := ![(-25/58 : ℚ), (-1/17 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (61/152 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(612399728151/10000000000000 : ℚ),(76549966019/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(344596835711/2000000000000 : ℚ),(430746044639/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128852382699/1250000000000 : ℚ),(1030819061593/10000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-8141430313811/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (35994956688581/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1587537422098469/26730000000000000 : ℚ), (31929693656101/2972500000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
          pairSlope := ![(-19109288114891/208828125000000 : ℚ), (16309990842901/92890625000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
          pairLower := ![(-25/58 : ℚ), (-1/17 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (61/152 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581530736699/10000000000000 : ℚ),(5815307367/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327226878987/2000000000000 : ℚ),(204516799367/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(247085949613/2500000000000 : ℚ),(988343798453/10000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-43947121903/8000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (14595966950067/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-112189480319359/438000000000000 : ℚ), (27354682327969/3155000000000000 : ℚ), (-4090627278765151/4877500000000000 : ℚ)]
            pairSlope := ![(-16932521233789/17109375000000 : ℚ), (1316226857759/19718750000000 : ℚ), (4230760153956/2381591796875 : ℚ)]
            pairLower := ![(-11/14 : ℚ), (-1/10 : ℚ), (9/14 : ℚ)]
            pairUpper := ![(-19/64 : ℚ), (91/352 : ℚ), (937/1024 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32314060221/10000000000000 : ℚ),(16157030111/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13514784213/500000000000 : ℚ),(270295684261/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(3033256096507/10000000000000 : ℚ),(758314024127/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(259266597287/10000000000000 : ℚ),(32408324661/1250000000000 : ℚ)⟩, ⟨(7868410558171/10000000000000 : ℚ),(1967102639543/2500000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-406815214397/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (5347359878993/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-186815395199533/730000000000000 : ℚ), (50737747687299/6310000000000000 : ℚ), (-16636599451938589/19510000000000000 : ℚ)]
            pairSlope := ![(-11194293967059/11406250000000 : ℚ), (1234900144049/19718750000000 : ℚ), (8516507117741/4763183593750 : ℚ)]
            pairLower := ![(-11/14 : ℚ), (-1/10 : ℚ), (9/14 : ℚ)]
            pairUpper := ![(-19/64 : ℚ), (91/352 : ℚ), (937/1024 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14529114799/5000000000000 : ℚ),(29058229599/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243061812681/10000000000000 : ℚ),(121530906341/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(121155046509/5000000000000 : ℚ),(242310093019/10000000000000 : ℚ)⟩, ⟨(979194594141/1250000000000 : ℚ),(7833556753129/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-956791392627/40000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (7371295573077/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5175638542035649/59190000000000000 : ℚ), (-5749835784919/11690000000000000 : ℚ), (-20132516804469/22175000000000 : ℚ)]
            pairSlope := ![(-134804099819263/231210937500000 : ℚ), (5751849090493/36531250000000 : ℚ), (4020815913107/2165527343750 : ℚ)]
            pairLower := ![(-277/448 : ℚ), (1/320 : ℚ), (303/448 : ℚ)]
            pairUpper := ![(-151/928 : ℚ), (59/176 : ℚ), (473/512 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140704616561/10000000000000 : ℚ),(70352308281/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(682527367877/10000000000000 : ℚ),(341263683939/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(682629020379/2500000000000 : ℚ),(2730516081517/10000000000000 : ℚ)⟩, ⟨(344449/2000000000000 : ℚ),(861123/5000000000000 : ℚ)⟩, ⟨(695784027523/2000000000000 : ℚ),(217432508601/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(9284707679/1250000000000 : ℚ),(74277661433/10000000000000 : ℚ)⟩, ⟨(130724273527/2500000000000 : ℚ),(522897094109/10000000000000 : ℚ)⟩, ⟨(8074138324023/10000000000000 : ℚ),(1009267290503/1250000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-1820311850921/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (13875612565859/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1272579480427627/14797500000000000 : ℚ), (-1361113726593/2922500000000000 : ℚ), (-8198665341863743/8870000000000000 : ℚ)]
            pairSlope := ![(-13183983245419/23121093750000 : ℚ), (217838551117/1461250000000 : ℚ), (32414611236651/17324218750000 : ℚ)]
            pairLower := ![(-277/448 : ℚ), (1/320 : ℚ), (303/448 : ℚ)]
            pairUpper := ![(-151/928 : ℚ), (59/176 : ℚ), (473/512 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16252784383/1250000000000 : ℚ),(26004455013/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157677415521/2500000000000 : ℚ),(126141932417/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2665660437507/10000000000000 : ℚ),(666415109377/2500000000000 : ℚ)⟩, ⟨(80671/625000000000 : ℚ),(1290737/10000000000000 : ℚ)⟩, ⟨(1705778728023/5000000000000 : ℚ),(3411557456047/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67831226587/10000000000000 : ℚ),(16957806647/2500000000000 : ℚ)⟩, ⟨(495088906911/10000000000000 : ℚ),(15471528341/312500000000 : ℚ)⟩, ⟨(8042216204139/10000000000000 : ℚ),(402110810207/500000000000 : ℚ)⟩] }
        )
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-7434281949021/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (48647164694931/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32395967298139/533125000000000 : ℚ), (95364760880233/14150000000000000 : ℚ), (-432247851589/312500000000 : ℚ)]
            pairSlope := ![(-323507931663343/533125000000000 : ℚ), (60083736441729/442187500000000 : ℚ), (744747851589/312500000000 : ℚ)]
            pairLower := ![(-19/28 : ℚ), (-1/21 : ℚ), (6/7 : ℚ)]
            pairUpper := ![(-11/106 : ℚ), (59/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2733191893/125000000000 : ℚ),(218655351441/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225218355069/2500000000000 : ℚ),(900873420277/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3510007447499/10000000000000 : ℚ),(1404002979/4000000000 : ℚ)⟩, ⟨(269158379/1000000000000 : ℚ),(2691583791/10000000000000 : ℚ)⟩, ⟨(1319087678547/2000000000000 : ℚ),(206107449773/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(22051310967/10000000000000 : ℚ),(2756413871/1250000000000 : ℚ)⟩, ⟨(130724273527/2500000000000 : ℚ),(522897094109/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-2851956935713/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (18464658131271/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-127583604051577/2132500000000000 : ℚ), (44999808087961/7075000000000000 : ℚ), (-7093202697233/5000000000000 : ℚ)]
            pairSlope := ![(-1269903409106409/2132500000000000 : ℚ), (56915788628391/442187500000000 : ℚ), (12093202697233/5000000000000 : ℚ)]
            pairLower := ![(-19/28 : ℚ), (-1/21 : ℚ), (6/7 : ℚ)]
            pairUpper := ![(-11/106 : ℚ), (59/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50927802423/2500000000000 : ℚ),(203711209693/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83930264233/1000000000000 : ℚ),(839302642331/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(860652481141/2500000000000 : ℚ),(688521984913/2000000000000 : ℚ)⟩, ⟨(2311516189/10000000000000 : ℚ),(231151619/1000000000000 : ℚ)⟩, ⟨(6544799229361/10000000000000 : ℚ),(3272399614681/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3937936877/2000000000000 : ℚ),(9844842193/5000000000000 : ℚ)⟩, ⟨(495088906911/10000000000000 : ℚ),(15471528341/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-6620936180407/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (45224607434931/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3144836885111/857500000000000 : ℚ), (1426869113039/131200000000000 : ℚ), (-16343682148043/12500000000000 : ℚ)]
            pairSlope := ![(-1460265315107/3430000000000 : ℚ), (1165090697311/13120000000000 : ℚ), (28843682148043/12500000000000 : ℚ)]
            pairLower := ![(-3/5 : ℚ), (-1/10 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(-1/116 : ℚ), (49/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194733417069/10000000000000 : ℚ),(19473341707/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209373182569/2500000000000 : ℚ),(837492730277/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2517725485491/10000000000000 : ℚ),(629431371373/2500000000000 : ℚ)⟩, ⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(117589479577/200000000000 : ℚ),(5879473978851/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(185441778037/5000000000000 : ℚ),(14835342243/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-2534495312171/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (17128790541863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1226385238129/343000000000000 : ℚ), (162527898179/16000000000000 : ℚ), (-523327860989/390625000000 : ℚ)]
            pairSlope := ![(-1423443427683/3430000000000 : ℚ), (670377138087/8000000000000 : ℚ), (913952860989/390625000000 : ℚ)]
            pairLower := ![(-3/5 : ℚ), (-1/10 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(-1/116 : ℚ), (49/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181035379439/10000000000000 : ℚ),(2262942243/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(389290694133/5000000000000 : ℚ),(778581388267/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2454233831569/10000000000000 : ℚ),(245423383157/1000000000000 : ℚ)⟩, ⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(1164385955667/2000000000000 : ℚ),(181935305573/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(348932946649/10000000000000 : ℚ),(6978658933/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-141919234609/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (11083882280283/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5028451371443/173000000000000 : ℚ), (430686484949/21250000000000 : ℚ), (-114183709185747/205000000000000 : ℚ)]
          pairSlope := ![(-30878659371699/54062500000000 : ℚ), (290315125107/21250000000000 : ℚ), (71158098036/50048828125 : ℚ)]
          pairLower := ![(-11/16 : ℚ), (-2/9 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(-7/136 : ℚ), (1/4 : ℚ), (881/1024 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5217618919/2500000000000 : ℚ),(20870475677/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6414283727/312500000000 : ℚ),(41051415853/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(172316241271/10000000000000 : ℚ),(21539530159/1250000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3320547181/10000000000000 : ℚ),(1660273591/5000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(6662313575273/10000000000000 : ℚ),(3331156787637/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-260628613347/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (4027935761641/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-49425297650157/1730000000000000 : ℚ), (801565272841/42500000000000 : ℚ), (-207593251697623/369000000000000 : ℚ)]
          pairSlope := ![(-6061782064333/10812500000000 : ℚ), (550243683693/42500000000000 : ℚ), (640735912786/450439453125 : ℚ)]
          pairLower := ![(-11/16 : ℚ), (-2/9 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(-7/136 : ℚ), (1/4 : ℚ), (881/1024 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18616329523/10000000000000 : ℚ),(4654082381/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36617597833/2000000000000 : ℚ),(91543994583/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(159832682043/10000000000000 : ℚ),(39958170511/2500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(286277761/1000000000000 : ℚ),(2862777611/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(6612396196041/10000000000000 : ℚ),(3306198098021/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-5509901402733/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (40285220067603/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(151981791541989/3650000000000000 : ℚ), (430686484949/21250000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
          pairSlope := ![(-29977946196243/114062500000000 : ℚ), (290315125107/21250000000000 : ℚ), (1350244701001/625000000000 : ℚ)]
          pairLower := ![(-17/32 : ℚ), (-2/9 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(19/136 : ℚ), (1/4 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20256990451/1250000000000 : ℚ),(162055923609/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186505648461/2500000000000 : ℚ),(149204518769/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(172316241271/10000000000000 : ℚ),(21539530159/1250000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-2102028463679/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (15206186332513/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(29272037400549/730000000000000 : ℚ), (801565272841/42500000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
          pairSlope := ![(-2909706111901/11406250000000 : ℚ), (550243683693/42500000000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
          pairLower := ![(-17/32 : ℚ), (-2/9 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(19/136 : ℚ), (1/4 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150144890261/10000000000000 : ℚ),(75072445131/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(691190287841/10000000000000 : ℚ),(345595143921/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(159832682043/10000000000000 : ℚ),(39958170511/2500000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (3/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-33803680580511/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (126235253690181/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-242288057399/65000000000000 : ℚ), (-10671741580307249/72290000000000000 : ℚ), (-1352373579939929/1197500000000000 : ℚ)]
            pairSlope := ![(-486302975973/2031250000000 : ℚ), (1413631735963513/2259062500000000 : ℚ), (9830760570231/4677734375000 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (49/166 : ℚ), (803/1024 : ℚ)]
            pairUpper := ![(-1/64 : ℚ), (191/352 : ℚ), (361/384 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39769035977/400000000000 : ℚ),(497112949713/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2337689883151/10000000000000 : ℚ),(146105617697/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(185441778037/5000000000000 : ℚ),(14835342243/400000000000 : ℚ)⟩, ⟨(2593534883231/5000000000000 : ℚ),(5187069766463/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(76768824651/400000000000 : ℚ),(479805154069/2500000000000 : ℚ)⟩, ⟨(8463989956539/10000000000000 : ℚ),(423199497827/500000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-13336688777549/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (49277025749809/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-116092807719/32500000000000 : ℚ), (-5260719546302207/36145000000000000 : ℚ), (-345476171113363/299375000000000 : ℚ)]
            pairSlope := ![(-93154775601/406250000000 : ℚ), (1380920478580093/2259062500000000 : ℚ), (4970240017911/2338867187500 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (49/166 : ℚ), (803/1024 : ℚ)]
            pairUpper := ![(-1/64 : ℚ), (191/352 : ℚ), (361/384 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(476310313483/5000000000000 : ℚ),(952620626967/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2239864806809/10000000000000 : ℚ),(223986480681/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(348932946649/10000000000000 : ℚ),(6978658933/200000000000 : ℚ)⟩, ⟨(5124398185701/10000000000000 : ℚ),(2562199092851/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(186144168551/1000000000000 : ℚ),(1861441685511/10000000000000 : ℚ)⟩, ⟨(337515661239/400000000000 : ℚ),(263684110343/312500000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-51110259501333/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (163767206226123/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(111585476369683/11030000000000000 : ℚ), (-7694968186391/32980000000000 : ℚ), (-5077555456181607/4265000000000000 : ℚ)]
            pairSlope := ![(-5220282326193/86171875000000 : ℚ), (834527568931991/1030625000000000 : ℚ), (9034015791807/4165039062500 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (125/332 : ℚ), (1657/2048 : ℚ)]
            pairUpper := ![(43/368 : ℚ), (53/88 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375810731627/2500000000000 : ℚ),(1503242926509/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(379090755153/1250000000000 : ℚ),(121309041649/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(715458106999/10000000000000 : ℚ),(715458107/10000000000 : ℚ)⟩, ⟨(1410976921061/2500000000000 : ℚ),(1128781536849/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7594789273/2500000000000 : ℚ),(30379157093/10000000000000 : ℚ)⟩, ⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(8655246281513/10000000000000 : ℚ),(4327623140757/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-20319686540171/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (64419249473887/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(25859330899903/2757500000000000 : ℚ), (-477800453493987/2061250000000000 : ℚ), (-2077308754247499/1706000000000000 : ℚ)]
            pairSlope := ![(-612940773481/10771484375000 : ℚ), (410514378120451/515312500000000 : ℚ), (9143071814073/4165039062500 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (125/332 : ℚ), (1657/2048 : ℚ)]
            pairUpper := ![(43/368 : ℚ), (53/88 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1451406181439/10000000000000 : ℚ),(4535644317/31250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1464073851679/5000000000000 : ℚ),(2928147703359/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(136270798659/2000000000000 : ℚ),(42584624581/625000000000 : ℚ)⟩, ⟨(5584438715921/10000000000000 : ℚ),(2792219357961/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5457412071/2000000000000 : ℚ),(6821765089/2500000000000 : ℚ)⟩, ⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(2158032330153/2500000000000 : ℚ),(8632129320613/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-47330419634983/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (156033420186069/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(185276045361/11875000000000 : ℚ), (-10671741580307249/72290000000000000 : ℚ), (-30269500667/20751953125 : ℚ)]
            pairSlope := ![(-70997853199/742187500000 : ℚ), (1413631735963513/2259062500000000 : ℚ), (51021453792/20751953125 : ℚ)]
            pairLower := ![(-41/128 : ℚ), (49/166 : ℚ), (1827/2048 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (191/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1392071165733/10000000000000 : ℚ),(696035582867/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2889507781223/10000000000000 : ℚ),(361188472653/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(185441778037/5000000000000 : ℚ),(14835342243/400000000000 : ℚ)⟩, ⟨(1469376880563/2000000000000 : ℚ),(57397534397/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(76768824651/400000000000 : ℚ),(479805154069/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-18790197810703/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (12257966307081/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8336281365013/570000000000000 : ℚ), (-5260719546302207/36145000000000000 : ℚ), (-403960244232/269775390625 : ℚ)]
            pairSlope := ![(-50499788597/556640625000 : ℚ), (1380920478580093/2259062500000000 : ℚ), (673735634857/269775390625 : ℚ)]
            pairLower := ![(-41/128 : ℚ), (49/166 : ℚ), (1827/2048 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (191/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1342156986477/10000000000000 : ℚ),(671078493239/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2785901433427/10000000000000 : ℚ),(696475358357/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(348932946649/10000000000000 : ℚ),(6978658933/200000000000 : ℚ)⟩, ⟨(7305057460571/10000000000000 : ℚ),(1826264365143/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(186144168551/1000000000000 : ℚ),(1861441685511/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-66104744666441/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (192562637090409/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(321686722435357/23970000000000000 : ℚ), (-7694968186391/32980000000000 : ℚ), (-1418365068791/954589843750 : ℚ)]
            pairSlope := ![(1484816447021/46816406250000 : ℚ), (834527568931991/1030625000000000 : ℚ), (2372954912541/954589843750 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (125/332 : ℚ), (3705/4096 : ℚ)]
            pairUpper := ![(11/46 : ℚ), (53/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194425719607/1000000000000 : ℚ),(1944257196071/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3565974760933/10000000000000 : ℚ),(1782987380467/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(715458106999/10000000000000 : ℚ),(715458107/10000000000 : ℚ)⟩, ⟨(3813522543729/5000000000000 : ℚ),(7627045087459/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3281966399/156250000000 : ℚ),(210045849537/10000000000000 : ℚ)⟩, ⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-5281296120063/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (76107896402087/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(24801733492483/1997500000000000 : ℚ), (-477800453493987/2061250000000000 : ℚ), (-728264716374/477294921875 : ℚ)]
            pairSlope := ![(232912605851/7802734375000 : ℚ), (410514378120451/515312500000000 : ℚ), (1205559638249/477294921875 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (125/332 : ℚ), (3705/4096 : ℚ)]
            pairUpper := ![(11/46 : ℚ), (53/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377235437147/2000000000000 : ℚ),(235772148217/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1729724918229/5000000000000 : ℚ),(3459449836459/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(136270798659/2000000000000 : ℚ),(42584624581/625000000000 : ℚ)⟩, ⟨(7588880723501/10000000000000 : ℚ),(3794440361751/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(195544608883/10000000000000 : ℚ),(48886152221/2500000000000 : ℚ)⟩, ⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-7001026700053/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (129041891800137/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1726995817560111/60310000000000000 : ℚ), (-68970643150611/530000000000000 : ℚ), (-506527754192261/515000000000000 : ℚ)]
          pairSlope := ![(-15252385953597/150775000000000 : ℚ), (16304534193413/26500000000000 : ℚ), (3898205717747/2011718750000 : ℚ)]
          pairLower := ![(-309/848 : ℚ), (1/4 : ℚ), (369/512 : ℚ)]
          pairUpper := ![(19/104 : ℚ), (47/82 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514781375003/5000000000000 : ℚ),(1029562750007/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477932932593/2000000000000 : ℚ),(1194832331483/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(130993301791/2000000000000 : ℚ),(163741627239/2500000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2064963113903/5000000000000 : ℚ),(4129926227807/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10154176463/1000000000000 : ℚ),(101541764631/10000000000000 : ℚ)⟩, ⟨(1112594270991/5000000000000 : ℚ),(2225188541983/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-13819637455327/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (10081042159441/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1628826695153513/60310000000000000 : ℚ), (-67957592235841/530000000000000 : ℚ), (-516347048711083/515000000000000 : ℚ)]
          pairSlope := ![(-364797072983759/3769375000000000 : ℚ), (39834524149627/66250000000000 : ℚ), (3932701890851/2011718750000 : ℚ)]
          pairLower := ![(-309/848 : ℚ), (1/4 : ℚ), (369/512 : ℚ)]
          pairUpper := ![(19/104 : ℚ), (47/82 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(987116961093/10000000000000 : ℚ),(493558480547/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2291145945327/10000000000000 : ℚ),(143196621583/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(622726324039/10000000000000 : ℚ),(15568158101/250000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(16251374769/40000000000 : ℚ),(4062843692251/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11658447801/1250000000000 : ℚ),(93267582409/10000000000000 : ℚ)⟩, ⟨(1082059194307/5000000000000 : ℚ),(432823677723/2000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-53350843342051/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (168251504718843/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(329264457521063/10307500000000000 : ℚ), (-68970643150611/530000000000000 : ℚ), (-970601024863/698242187500 : ℚ)]
          pairSlope := ![(66689048189777/1288437500000000 : ℚ), (16304534193413/26500000000000 : ℚ), (1668843212363/698242187500 : ℚ)]
          pairLower := ![(-397/1696 : ℚ), (1/4 : ℚ), (881/1024 : ℚ)]
          pairUpper := ![(17/52 : ℚ), (47/82 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(313828490247/2000000000000 : ℚ),(392285612809/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194735537869/625000000000 : ℚ),(623153721181/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24785323509/1250000000000 : ℚ),(198282588073/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(6662313575273/10000000000000 : ℚ),(3331156787637/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(1112594270991/5000000000000 : ℚ),(2225188541983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-4245464971487/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (13247158491589/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(247598008237357/8246000000000000 : ℚ), (-67957592235841/530000000000000 : ℚ), (-90505428589/63476562500 : ℚ)]
          pairSlope := ![(63776626116879/1288437500000000 : ℚ), (39834524149627/66250000000000 : ℚ), (153981991089/63476562500 : ℚ)]
          pairLower := ![(-397/1696 : ℚ), (1/4 : ℚ), (881/1024 : ℚ)]
          pairUpper := ![(17/52 : ℚ), (47/82 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(303247497963/2000000000000 : ℚ),(189529686227/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3010717838997/10000000000000 : ℚ),(1505358919499/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(184396558717/10000000000000 : ℚ),(92198279359/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(6612396196041/10000000000000 : ℚ),(3306198098021/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1082059194307/5000000000000 : ℚ),(432823677723/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-13857223064017/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (72000049476483/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-788435172029947/28430000000000000 : ℚ), (-82557640397977/1945000000000000 : ℚ), (-12829738366599969/11810000000000000 : ℚ)]
            pairSlope := ![(-8875685275919/27763671875000 : ℚ), (3944150212233/12156250000000 : ℚ), (23677719088359/11533203125000 : ℚ)]
            pairLower := ![(-101/224 : ℚ), (25/168 : ℚ), (43/56 : ℚ)]
            pairUpper := ![(-311/3392 : ℚ), (145/352 : ℚ), (955/1024 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203782692117/5000000000000 : ℚ),(81513076847/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333333562391/2500000000000 : ℚ),(266666849913/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(582060414239/5000000000000 : ℚ),(1164120828479/10000000000000 : ℚ)⟩, ⟨(58358344413/10000000000000 : ℚ),(29179172207/5000000000000 : ℚ)⟩, ⟨(2450344580629/5000000000000 : ℚ),(4900689161259/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7892094503/5000000000000 : ℚ),(15784189007/10000000000000 : ℚ)⟩, ⟨(912070511563/10000000000000 : ℚ),(228017627891/2500000000000 : ℚ)⟩, ⟨(1656644091919/2000000000000 : ℚ),(2070805114899/2500000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-5377596833837/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (27645511433331/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-76179560050159/2843000000000000 : ℚ), (-159640773043147/3890000000000000 : ℚ), (-13100843465226447/11810000000000000 : ℚ)]
            pairSlope := ![(-13660993732001/44421875000000 : ℚ), (94646767312251/303906250000000 : ℚ), (2392593166257/1153320312500 : ℚ)]
            pairLower := ![(-101/224 : ℚ), (25/168 : ℚ), (43/56 : ℚ)]
            pairUpper := ![(-311/3392 : ℚ), (145/352 : ℚ), (955/1024 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192057029779/5000000000000 : ℚ),(384114059559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62830707803/500000000000 : ℚ),(1256614156061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1118669319889/10000000000000 : ℚ),(111866931989/1000000000000 : ℚ)⟩, ⟨(6631999917/1250000000000 : ℚ),(53055999337/10000000000000 : ℚ)⟩, ⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14006753959/10000000000000 : ℚ),(350168849/250000000000 : ℚ)⟩, ⟨(436254265089/5000000000000 : ℚ),(872508530179/10000000000000 : ℚ)⟩, ⟨(4127189361781/5000000000000 : ℚ),(8254378723563/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-21588727301963/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (19036999562841/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(368783156036003/91990000000000000 : ℚ), (-82557640397977/1945000000000000 : ℚ), (-5853637668759/4062500000000 : ℚ)]
            pairSlope := ![(-120929127038349/718671875000000 : ℚ), (3944150212233/12156250000000 : ℚ), (9916137668759/4062500000000 : ℚ)]
            pairLower := ![(-163/448 : ℚ), (25/168 : ℚ), (99/112 : ℚ)]
            pairUpper := ![(5/212 : ℚ), (145/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(634962567703/10000000000000 : ℚ),(79370320963/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1762685144707/10000000000000 : ℚ),(440671286177/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(326156395157/5000000000000 : ℚ),(130462558063/2000000000000 : ℚ)⟩, ⟨(58358344413/10000000000000 : ℚ),(29179172207/5000000000000 : ℚ)⟩, ⟨(286672712357/400000000000 : ℚ),(3583408904463/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(100937419/2500000000000 : ℚ),(403749677/10000000000000 : ℚ)⟩, ⟨(912070511563/10000000000000 : ℚ),(228017627891/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-8447045395891/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (36849032891627/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(350179759336353/91990000000000000 : ℚ), (-159640773043147/3890000000000000 : ℚ), (-12015804945177/8125000000000 : ℚ)]
            pairSlope := ![(-229953901585247/1437343750000000 : ℚ), (94646767312251/303906250000000 : ℚ), (20140804945177/8125000000000 : ℚ)]
            pairLower := ![(-163/448 : ℚ), (25/168 : ℚ), (99/112 : ℚ)]
            pairUpper := ![(5/212 : ℚ), (145/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(603360385419/10000000000000 : ℚ),(30168019271/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104684752533/625000000000 : ℚ),(1674956040529/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(620156605123/10000000000000 : ℚ),(155039151281/2500000000000 : ℚ)⟩, ⟨(6631999917/1250000000000 : ℚ),(53055999337/10000000000000 : ℚ)⟩, ⟨(222585692209/312500000000 : ℚ),(7122742150689/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(167383983/5000000000000 : ℚ),(334767967/10000000000000 : ℚ)⟩, ⟨(436254265089/5000000000000 : ℚ),(872508530179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-26880429080567/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (109273539368547/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(421822799767681/79350000000000000 : ℚ), (-1416210534641/13953125000000 : ℚ), (-3028428849404073/2630000000000000 : ℚ)]
            pairSlope := ![(-122182152904259/1239843750000000 : ℚ), (281130612742749/558125000000000 : ℚ), (10918656634767/5136718750000 : ℚ)]
            pairLower := ![(-127/448 : ℚ), (83/336 : ℚ), (89/112 : ℚ)]
            pairUpper := ![(43/848 : ℚ), (43/88 : ℚ), (241/256 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(790600855309/10000000000000 : ℚ),(79060085531/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101179203119/500000000000 : ℚ),(2023584062381/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(332521253347/10000000000000 : ℚ),(83130313337/2500000000000 : ℚ)⟩, ⟨(114647556979/5000000000000 : ℚ),(229295113959/10000000000000 : ℚ)⟩, ⟨(336003943169/625000000000 : ℚ),(1075212618141/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1594652409/5000000000000 : ℚ),(3189304819/10000000000000 : ℚ)⟩, ⟨(1446310753537/10000000000000 : ℚ),(723155376769/5000000000000 : ℚ)⟩, ⟨(4247839636033/5000000000000 : ℚ),(8495679272067/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-10560320937821/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (8495045870069/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8216537635553/1653125000000000 : ℚ), (-27746617907649/279062500000000 : ℚ), (-386949933389991/328750000000000 : ℚ)]
            pairSlope := ![(-38270087338217/413281250000000 : ℚ), (272955910598217/558125000000000 : ℚ), (11044040844529/5136718750000 : ℚ)]
            pairLower := ![(-127/448 : ℚ), (83/336 : ℚ), (89/112 : ℚ)]
            pairUpper := ![(43/848 : ℚ), (43/88 : ℚ), (241/256 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377154319207/5000000000000 : ℚ),(150861727683/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1930692243197/10000000000000 : ℚ),(965346121599/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(78052299583/2500000000000 : ℚ),(312209198333/10000000000000 : ℚ)⟩, ⟨(21381183521/1000000000000 : ℚ),(213811835211/10000000000000 : ℚ)⟩, ⟨(1062925807211/2000000000000 : ℚ),(664328629507/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2747575651/10000000000000 : ℚ),(686893913/2500000000000 : ℚ)⟩, ⟨(1395439153817/10000000000000 : ℚ),(697719576909/5000000000000 : ℚ)⟩, ⟨(8470069277349/10000000000000 : ℚ),(169401385547/200000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-36725623073401/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (132999677351757/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(25116301377769/2652031250000000 : ℚ), (-1416210534641/13953125000000 : ℚ), (-1056593464769/718750000000 : ℚ)]
            pairSlope := ![(-29921621851527/1326015625000000 : ℚ), (281130612742749/558125000000000 : ℚ), (1775343464769/718750000000 : ℚ)]
            pairLower := ![(-185/896 : ℚ), (83/336 : ℚ), (201/224 : ℚ)]
            pairUpper := ![(8/53 : ℚ), (43/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108016538451/1000000000000 : ℚ),(1080165384511/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492591397599/2000000000000 : ℚ),(615739246999/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(35324176759/2500000000000 : ℚ),(141296707037/10000000000000 : ℚ)⟩, ⟨(114647556979/5000000000000 : ℚ),(229295113959/10000000000000 : ℚ)⟩, ⟨(7463795050329/10000000000000 : ℚ),(746379505033/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60645435199/10000000000000 : ℚ),(37903397/6250000000 : ℚ)⟩, ⟨(1446310753537/10000000000000 : ℚ),(723155376769/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-14511755835287/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (51997346293453/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1476980832857133/169730000000000000 : ℚ), (-27746617907649/279062500000000 : ℚ), (-5424096043801/3593750000000 : ℚ)]
            pairSlope := ![(-27975260485977/1326015625000000 : ℚ), (272955910598217/558125000000000 : ℚ), (9017846043801/3593750000000 : ℚ)]
            pairLower := ![(-185/896 : ℚ), (83/336 : ℚ), (201/224 : ℚ)]
            pairUpper := ![(8/53 : ℚ), (43/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1036553988233/10000000000000 : ℚ),(518276994117/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2363515740611/10000000000000 : ℚ),(590878935153/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26115913543/2000000000000 : ℚ),(32644891929/2500000000000 : ℚ)⟩, ⟨(21381183521/1000000000000 : ℚ),(213811835211/10000000000000 : ℚ)⟩, ⟨(7423472558913/10000000000000 : ℚ),(3711736279457/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1724204779/312500000000 : ℚ),(55174552929/10000000000000 : ℚ)⟩, ⟨(1395439153817/10000000000000 : ℚ),(697719576909/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-10917171899263/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (2478474908757/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-700428005647129/105730000000000000 : ℚ), (-892005904107/35890000000000 : ℚ), (-17475544602728891/18610000000000000 : ℚ)]
            pairSlope := ![(-77433563113449/330406250000000 : ℚ), (28716215916079/112156250000000 : ℚ), (4273883334749/2271728515625 : ℚ)]
            pairLower := ![(-49/120 : ℚ), (17/160 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(-53/1856 : ℚ), (125/332 : ℚ), (3705/4096 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(321093291153/10000000000000 : ℚ),(160546645577/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147442087387/10000000000000 : ℚ),(286860521847/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(445358818429/5000000000000 : ℚ),(890717636859/10000000000000 : ℚ)⟩, ⟨(23501096973/10000000000000 : ℚ),(11750548487/5000000000000 : ℚ)⟩, ⟨(3870816909/9765625000 : ℚ),(3963716514817/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(676681531/10000000000000 : ℚ),(169170383/2500000000000 : ℚ)⟩, ⟨(715458106999/10000000000000 : ℚ),(715458107/10000000000 : ℚ)⟩, ⟨(3813522543729/5000000000000 : ℚ),(7627045087459/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-4217977804527/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (23686368367541/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-670668447459959/105730000000000000 : ℚ), (-107043209741957/4486250000000000 : ℚ), (-17798859764621013/18610000000000000 : ℚ)]
            pairSlope := ![(-74049325398141/330406250000000 : ℚ), (2192345506157/8972500000000 : ℚ), (8615861482067/4543457031250 : ℚ)]
            pairLower := ![(-49/120 : ℚ), (17/160 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(-53/1856 : ℚ), (125/332 : ℚ), (3705/4096 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301284128893/10000000000000 : ℚ),(150642064447/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215330621523/2000000000000 : ℚ),(33645409613/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(212927032801/2500000000000 : ℚ),(170341626241/2000000000000 : ℚ)⟩, ⟨(525224033/250000000000 : ℚ),(21008961321/10000000000000 : ℚ)⟩, ⟨(1948184329879/5000000000000 : ℚ),(3896368659759/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(566459961/10000000000000 : ℚ),(283229981/5000000000000 : ℚ)⟩, ⟨(136270798659/2000000000000 : ℚ),(42584624581/625000000000 : ℚ)⟩, ⟨(7588880723501/10000000000000 : ℚ),(3794440361751/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-22873047773269/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (98712083109159/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(205901068438823/24460000000000000 : ℚ), (-2481015261775593/32995000000000000 : ℚ), (-210979882395283/207500000000000 : ℚ)]
            pairSlope := ![(-17678987709447/305750000000000 : ℚ), (5531952412893/12888671875000 : ℚ), (2397393250651/1215820312500 : ℚ)]
            pairLower := ![(-59/240 : ℚ), (67/320 : ℚ), (333/448 : ℚ)]
            pairUpper := ![(49/464 : ℚ), (38/83 : ℚ), (939/1024 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168184174803/2500000000000 : ℚ),(672736699213/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914000769529/5000000000000 : ℚ),(1828001539059/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56580930777/2500000000000 : ℚ),(226323723109/10000000000000 : ℚ)⟩, ⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(4488991599387/10000000000000 : ℚ),(1122247899847/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(23116967827/10000000000000 : ℚ),(5779241957/2500000000000 : ℚ)⟩, ⟨(48524922761/400000000000 : ℚ),(606561534513/5000000000000 : ℚ)⟩, ⟨(7913839100317/10000000000000 : ℚ),(3956919550159/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-8959145377921/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (38255392837871/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(190425732401411/24460000000000000 : ℚ), (-4837760929833527/65990000000000000 : ℚ), (-4303638812465433/4150000000000000 : ℚ)]
            pairSlope := ![(-16558784692197/305750000000000 : ℚ), (21392424650739/51554687500000 : ℚ), (24197069648591/12158203125000 : ℚ)]
            pairLower := ![(-59/240 : ℚ), (67/320 : ℚ), (333/448 : ℚ)]
            pairUpper := ![(49/464 : ℚ), (38/83 : ℚ), (939/1024 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159984738891/2500000000000 : ℚ),(127987791113/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173888149263/1000000000000 : ℚ),(1738881492631/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(210990119111/10000000000000 : ℚ),(26373764889/1250000000000 : ℚ)⟩, ⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(552862478857/1250000000000 : ℚ),(4422899830857/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1032963029/500000000000 : ℚ),(20659260581/10000000000000 : ℚ)⟩, ⟨(583324397303/5000000000000 : ℚ),(1166648794607/10000000000000 : ℚ)⟩, ⟨(7879624066369/10000000000000 : ℚ),(787962406637/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-20223142184999/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (18269666308737/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(56928267840801/4730000000000000 : ℚ), (-892005904107/35890000000000 : ℚ), (-1076890950981/781250000000 : ℚ)]
            pairSlope := ![(-5264188704151/59125000000000 : ℚ), (28716215916079/112156250000000 : ℚ), (1858140950981/781250000000 : ℚ)]
            pairLower := ![(-3/10 : ℚ), (17/160 : ℚ), (383/448 : ℚ)]
            pairUpper := ![(25/232 : ℚ), (125/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(594798299557/10000000000000 : ℚ),(297399149779/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1691635769327/10000000000000 : ℚ),(105727235583/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(23501096973/10000000000000 : ℚ),(11750548487/5000000000000 : ℚ)⟩, ⟨(163729170133/250000000000 : ℚ),(6549166805321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(715458106999/10000000000000 : ℚ),(715458107/10000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-1580632445943/16000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (35320975005591/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(26601578886011/2365000000000000 : ℚ), (-107043209741957/4486250000000000 : ℚ), (-14357500424331/10156250000000 : ℚ)]
            pairSlope := ![(-1243318895817/14781250000000 : ℚ), (2192345506157/8972500000000 : ℚ), (24513750424331/10156250000000 : ℚ)]
            pairLower := ![(-3/10 : ℚ), (17/160 : ℚ), (383/448 : ℚ)]
            pairUpper := ![(25/232 : ℚ), (125/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112902317567/2000000000000 : ℚ),(141127896959/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(160549886389/1000000000000 : ℚ),(1605498863891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(525224033/250000000000 : ℚ),(21008961321/10000000000000 : ℚ)⟩, ⟨(3249017826833/5000000000000 : ℚ),(6498035653667/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(136270798659/2000000000000 : ℚ),(42584624581/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-35041564479253/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (129126433565583/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(11547293405539/1085000000000000 : ℚ), (-2481015261775593/32995000000000000 : ℚ), (-2541410478723/1796875000000 : ℚ)]
            pairSlope := ![(3385141772763/108500000000000 : ℚ), (5531952412893/12888671875000 : ℚ), (4338285478723/1796875000000 : ℚ)]
            pairLower := ![(-3/20 : ℚ), (67/320 : ℚ), (781/896 : ℚ)]
            pairUpper := ![(13/58 : ℚ), (38/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257658562347/2500000000000 : ℚ),(1030634249389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1195615125607/5000000000000 : ℚ),(478246050243/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(3450612329027/5000000000000 : ℚ),(1380244931611/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(48524922761/400000000000 : ℚ),(606561534513/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-13834286485261/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (50439205350413/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2128767459811/217000000000000 : ℚ), (-4837760929833527/65990000000000000 : ℚ), (-2607542311217/1796875000000 : ℚ)]
            pairSlope := ![(3173152277189/108500000000000 : ℚ), (21392424650739/51554687500000 : ℚ), (4404417311217/1796875000000 : ℚ)]
            pairLower := ![(-3/20 : ℚ), (67/320 : ℚ), (781/896 : ℚ)]
            pairUpper := ![(13/58 : ℚ), (38/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494081660187/5000000000000 : ℚ),(7905306563/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2292691152291/10000000000000 : ℚ),(573172788073/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(1713496908711/2500000000000 : ℚ),(1370797526969/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(583324397303/5000000000000 : ℚ),(1166648794607/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-19416100012917/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (89035784588367/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(15127949695967/721250000000000 : ℚ), (-822655935991757/17090000000000000 : ℚ), (-197065940566131/275000000000000 : ℚ)]
            pairSlope := ![(-212686490013/2817382812500 : ℚ), (405656201063117/1068125000000000 : ℚ), (1739297946843/1074218750000 : ℚ)]
            pairLower := ![(-147/464 : ℚ), (19/136 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(173/1024 : ℚ), (143/304 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142765441271/2500000000000 : ℚ),(114212353017/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164881082571/1000000000000 : ℚ),(1648810825711/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(448908941943/10000000000000 : ℚ),(56113617743/1250000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(82208097093/10000000000000 : ℚ),(41104048547/5000000000000 : ℚ)⟩, ⟨(1305114531987/10000000000000 : ℚ),(326278632997/2500000000000 : ℚ)⟩, ⟨(7085667762029/10000000000000 : ℚ),(708566776203/1000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-7582051529693/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (34400846053871/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2834005634921137/144250000000000000 : ℚ), (-798997266099909/17090000000000000 : ℚ), (-249773057173/343750000000 : ℚ)]
            pairSlope := ![(-10110032646919/140869140625000 : ℚ), (391545628172977/1068125000000000 : ℚ), (2793622143/1718750000 : ℚ)]
            pairLower := ![(-147/464 : ℚ), (19/136 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(173/1024 : ℚ), (143/304 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270787554631/5000000000000 : ℚ),(541575109263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156367482063/1000000000000 : ℚ),(1563674820631/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52979546571/1250000000000 : ℚ),(423836372569/10000000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(75214557157/10000000000000 : ℚ),(37607278579/5000000000000 : ℚ)⟩, ⟨(1256816136639/10000000000000 : ℚ),(3927550427/31250000000 : ℚ)⟩, ⟨(7040606281239/10000000000000 : ℚ),(176015157031/250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-34036807812881/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (126782700047343/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(542115099636589/32830000000000000 : ℚ), (-874417466783137/7765000000000000 : ℚ), (-397098579074453/490000000000000 : ℚ)]
            pairSlope := ![(6857705442949/128242187500000 : ℚ), (271273935261007/485312500000000 : ℚ), (1327655694933/765625000000 : ℚ)]
            pairLower := ![(-153/928 : ℚ), (65/272 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(71/256 : ℚ), (41/76 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100108258273/1000000000000 : ℚ),(1001082582731/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1173913889327/5000000000000 : ℚ),(469565555731/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38481973107/5000000000000 : ℚ),(15392789243/2000000000000 : ℚ)⟩, ⟨(209666971451/10000000000000 : ℚ),(52416742863/2500000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-13430374548329/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (49497025498547/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4505607215647/293125000000000 : ℚ), (-1718305481908427/15530000000000000 : ℚ), (-80693257895081/98000000000000 : ℚ)]
            pairSlope := ![(926499073593/18320312500000 : ℚ), (10573625211387/19412500000000 : ℚ), (1335278995299/765625000000 : ℚ)]
            pairLower := ![(-153/928 : ℚ), (65/272 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(71/256 : ℚ), (41/76 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119914058467/1250000000000 : ℚ),(959312467737/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562466198847/2500000000000 : ℚ),(2249864795389/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2813225151/400000000000 : ℚ),(8791328597/1250000000000 : ℚ)⟩, ⟨(19518536209/1000000000000 : ℚ),(195185362091/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-57025354788329/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (7018302128841/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(566554987727/21562500000000 : ℚ), (-799526582493187/8210000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(98863660478/488525390625 : ℚ), (1089352947395163/2052500000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(-203/1760 : ℚ), (7/33 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (41/76 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(838608158651/5000000000000 : ℚ),(1677216317303/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3249213948537/10000000000000 : ℚ),(1624606974269/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(29332906591/10000000000000 : ℚ),(916653331/312500000000 : ℚ)⟩, ⟨(1519767211/100000000000 : ℚ),(151976721101/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-22717349160713/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (69157857155299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(17323668279833/690000000000000 : ℚ), (-784322959140827/8210000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(12183980301713/62531250000000 : ℚ), (265116022455273/513125000000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(-203/1760 : ℚ), (7/33 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (41/76 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(202833474649/1250000000000 : ℚ),(1622667797193/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785884740401/2500000000000 : ℚ),(628707792321/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13165103329/5000000000000 : ℚ),(26330206659/10000000000000 : ℚ)⟩, ⟨(4394973867/312500000000 : ℚ),(28127832749/2000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-42116731229189/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (144978770070009/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(49246500159767/1704700000000000 : ℚ), (-1774746155054401/35690000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(702614059101471/5327187500000000 : ℚ), (872541679328473/2230625000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(-151/928 : ℚ), (19/136 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(13/33 : ℚ), (37/77 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(309681847273/2500000000000 : ℚ),(1238727389093/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2684792038333/10000000000000 : ℚ),(1342396019167/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9284707679/1250000000000 : ℚ),(74277661433/10000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(161692326247/2000000000000 : ℚ),(202115407809/2500000000000 : ℚ)⟩, ⟨(691177673951/5000000000000 : ℚ),(1382355347903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-16684263123063/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (56824626065999/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4663541042447231/170470000000000000 : ℚ), (-1725188146104643/35690000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(134714492134101/1065437500000000 : ℚ), (210751637102237/557656250000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(-151/928 : ℚ), (19/136 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(13/33 : ℚ), (37/77 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1191733080217/10000000000000 : ℚ),(595866540109/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1291468774227/5000000000000 : ℚ),(516587509691/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(67831226587/10000000000000 : ℚ),(16957806647/2500000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96458587319/1250000000000 : ℚ),(771668698553/10000000000000 : ℚ)⟩, ⟨(333154171571/2500000000000 : ℚ),(266523337257/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-7299380292773/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (9617895655713/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(466087652987/40400000000000 : ℚ), (-6860318196113/6170000000000000 : ℚ), (-687375963766061/965000000000000 : ℚ)]
            pairSlope := ![(-5783859111877/37480468750000 : ℚ), (61825457854251/385625000000000 : ℚ), (379754755132/235595703125 : ℚ)]
            pairLower := ![(-95/256 : ℚ), (1/144 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(19/272 : ℚ), (35/104 : ℚ), (1795/2048 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53671913917/2500000000000 : ℚ),(214687655669/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(890545894047/10000000000000 : ℚ),(27829559189/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(14873777/10000000000000 : ℚ),(7436889/5000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3786767891/5000000000000 : ℚ),(7573535783/10000000000000 : ℚ)⟩, ⟨(6605469881/125000000000 : ℚ),(528437590481/10000000000000 : ℚ)⟩, ⟨(1400919393073/2000000000000 : ℚ),(3502298482683/5000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-2799256193143/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (18246792143239/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(11039651335501/1010000000000000 : ℚ), (-6498312724121/6170000000000000 : ℚ), (-261332292447059/361875000000000 : ℚ)]
            pairSlope := ![(-11018156862539/74960937500000 : ℚ), (1463730900489/9640625000000 : ℚ), (1143499660361/706787109375 : ℚ)]
            pairLower := ![(-95/256 : ℚ), (1/144 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(19/272 : ℚ), (35/104 : ℚ), (1795/2048 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199946870937/10000000000000 : ℚ),(99973435469/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414699821437/5000000000000 : ℚ),(6635197143/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(828739291/1250000000000 : ℚ),(6629914329/10000000000000 : ℚ)⟩, ⟨(250216210943/5000000000000 : ℚ),(500432421887/10000000000000 : ℚ)⟩, ⟨(6958568017683/10000000000000 : ℚ),(1739642004421/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-3520773501627/40000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (83708852400009/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(117016059477593/8792500000000000 : ℚ), (-6132903990677/176406250000000 : ℚ), (-13868003147489/17200000000000 : ℚ)]
            pairSlope := ![(-657694532101/68691406250000 : ℚ), (55368044432649/176406250000000 : ℚ), (1450947912963/839843750000 : ℚ)]
            pairLower := ![(-109/512 : ℚ), (35/288 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(13/68 : ℚ), (11/26 : ℚ), (457/512 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517760809061/10000000000000 : ℚ),(258880404531/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550163933333/10000000000000 : ℚ),(775081966667/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19183712749/1250000000000 : ℚ),(153469701993/10000000000000 : ℚ)⟩, ⟨(33777227797/10000000000000 : ℚ),(16888613899/5000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(114781788339/10000000000000 : ℚ),(5739089417/500000000000 : ℚ)⟩, ⟨(980239525791/10000000000000 : ℚ),(30632485181/312500000000 : ℚ)⟩, ⟨(7357746919461/10000000000000 : ℚ),(3678873459731/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1372381271959/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (32284040714673/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(86433739536959/7034000000000000 : ℚ), (-379080938861749/11290000000000000 : ℚ), (-42266577886303/51600000000000 : ℚ)]
            pairSlope := ![(-123685822217/13738281250000 : ℚ), (106303188857229/352812500000000 : ℚ), (875464318439/503906250000 : ℚ)]
            pairLower := ![(-109/512 : ℚ), (35/288 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(13/68 : ℚ), (11/26 : ℚ), (457/512 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98027233711/2000000000000 : ℚ),(122534042139/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1467456396121/10000000000000 : ℚ),(733728198061/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(142046480179/10000000000000 : ℚ),(7102324009/500000000000 : ℚ)⟩, ⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(52834148587/5000000000000 : ℚ),(4226731887/400000000000 : ℚ)⟩, ⟨(93897315757/1000000000000 : ℚ),(938973157571/10000000000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-18278905838903/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (17143159144509/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(45379748752127/2102500000000000 : ℚ), (-6860318196113/6170000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(-212053423787/82128906250000 : ℚ), (61825457854251/385625000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(-125/512 : ℚ), (1/144 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(65/272 : ℚ), (35/104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537614877613/10000000000000 : ℚ),(268807438807/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1587329550417/10000000000000 : ℚ),(793664775209/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111070351131/5000000000000 : ℚ),(222140702263/10000000000000 : ℚ)⟩, ⟨(14873777/10000000000000 : ℚ),(7436889/5000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(209666971451/10000000000000 : ℚ),(52416742863/2500000000000 : ℚ)⟩, ⟨(6605469881/125000000000 : ℚ),(528437590481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-7129999889877/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (33081103725857/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(169073670332963/8410000000000000 : ℚ), (-6498312724121/6170000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(-201171331359/82128906250000 : ℚ), (1463730900489/9640625000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(-125/512 : ℚ), (1/144 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(65/272 : ℚ), (35/104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254642853209/5000000000000 : ℚ),(509285706419/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1503686532993/10000000000000 : ℚ),(751843266497/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(207018969817/10000000000000 : ℚ),(103509484909/5000000000000 : ℚ)⟩, ⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(19518536209/1000000000000 : ℚ),(195185362091/10000000000000 : ℚ)⟩, ⟨(250216210943/5000000000000 : ℚ),(500432421887/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-32608035771209/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (123405256393227/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1057293612748663/76390000000000000 : ℚ), (-6132903990677/176406250000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
            pairSlope := ![(4380835907229/37299804687500 : ℚ), (55368044432649/176406250000000 : ℚ), (4142069841993/1796875000000 : ℚ)]
            pairLower := ![(-103/1024 : ℚ), (35/288 : ℚ), (105/128 : ℚ)]
            pairUpper := ![(23/68 : ℚ), (11/26 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(479529937811/5000000000000 : ℚ),(959059875623/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11426412629/50000000000 : ℚ),(2285282525801/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(405397083/200000000000 : ℚ),(20269854151/10000000000000 : ℚ)⟩, ⟨(33777227797/10000000000000 : ℚ),(16888613899/5000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(980239525791/10000000000000 : ℚ),(30632485181/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-12856390302039/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (48140197847863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(62178845086431/4774375000000000 : ℚ), (-379080938861749/11290000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
            pairSlope := ![(1039828453761/9324951171875 : ℚ), (106303188857229/352812500000000 : ℚ), (262487343963/112304687500 : ℚ)]
            pairLower := ![(-103/1024 : ℚ), (35/288 : ℚ), (105/128 : ℚ)]
            pairUpper := ![(23/68 : ℚ), (11/26 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(918313593001/10000000000000 : ℚ),(459156796501/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1094095405633/5000000000000 : ℚ),(2188190811267/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18070804487/10000000000000 : ℚ),(2258850561/1250000000000 : ℚ)⟩, ⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(93897315757/1000000000000 : ℚ),(938973157571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,0,-1,1/2] : Fin 4 → ℝ) i) ((![1/2,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/4,0,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1/2,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,0,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1/2,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart004
end

section
namespace HlawkaHalfFarEta12CoverPart034
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ)) 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-1/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-1254930426987/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (15870604905549/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(9345170574287/1965000000000000 : ℚ), (-42364345016081/18470000000000000 : ℚ), (-269657653247/2578125000000 : ℚ)]
          pairSlope := ![(-4649008079/61406250000 : ℚ), (100981701146223/577187500000000 : ℚ), (16883800792159/28359375000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/76 : ℚ), (11/56 : ℚ)]
          pairUpper := ![(73/1280 : ℚ), (101/288 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36909718439/10000000000000 : ℚ),(922742961/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293900090843/10000000000000 : ℚ),(73475022711/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(123495910671/10000000000000 : ℚ),(7718494417/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(4380309567/10000000000000 : ℚ),(68442337/156250000000 : ℚ)⟩, ⟨(590619786477/10000000000000 : ℚ),(295309893239/5000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-465817519647/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (5828669785697/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5781849793411/1310000000000000 : ℚ), (-10056239562607/4617500000000000 : ℚ), (-33971206594111/330000000000000 : ℚ)]
          pairSlope := ![(-36195834471/511718750000 : ℚ), (374333297481/2254638671875 : ℚ), (2063254464299/3544921875000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/76 : ℚ), (11/56 : ℚ)]
          pairUpper := ![(73/1280 : ℚ), (101/288 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33272679973/10000000000000 : ℚ),(16636339987/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264939535713/10000000000000 : ℚ),(132469767857/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(3557646817/312500000000 : ℚ),(22768939629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1897931147/5000000000000 : ℚ),(759172459/2000000000000 : ℚ)⟩, ⟨(560472665307/10000000000000 : ℚ),(140118166327/2500000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-4627728459611/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (36093994778259/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1244827719809/139375000000000 : ℚ), (-42364345016081/18470000000000000 : ℚ), (-100239016134683/302000000000000 : ℚ)]
          pairSlope := ![(6489062427/3484375000000 : ℚ), (100981701146223/577187500000000 : ℚ), (24622823756951/23593750000000 : ℚ)]
          pairLower := ![(-11/64 : ℚ), (1/76 : ℚ), (89/224 : ℚ)]
          pairUpper := ![(113/640 : ℚ), (101/288 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5444386423/400000000000 : ℚ),(4253426893/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(167101827677/2500000000000 : ℚ),(668407310709/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(206834688747/2500000000000 : ℚ),(827338754989/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23150793241/2500000000000 : ℚ),(18520634593/2000000000000 : ℚ)⟩, ⟨(590619786477/10000000000000 : ℚ),(295309893239/5000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-1759784039941/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (13580202944407/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(18251089363601/2230000000000000 : ℚ), (-10056239562607/4617500000000000 : ℚ), (-50162456078199/151000000000000 : ℚ)]
          pairSlope := ![(757037241/435546875000 : ℚ), (374333297481/2254638671875 : ℚ), (244181328391/235937500000 : ℚ)]
          pairLower := ![(-11/64 : ℚ), (1/76 : ℚ), (89/224 : ℚ)]
          pairUpper := ![(113/640 : ℚ), (101/288 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62849429997/5000000000000 : ℚ),(25139771999/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308640976009/5000000000000 : ℚ),(617281952019/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(790024332909/10000000000000 : ℚ),(79002433291/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(42456168227/5000000000000 : ℚ),(16982467291/2000000000000 : ℚ)⟩, ⟨(560472665307/10000000000000 : ℚ),(140118166327/2500000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-210974039533/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (5164332474807/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1189079317311/205000000000000 : ℚ), (4836889868949/1195000000000000 : ℚ), (-68879132589747/11290000000000000 : ℚ)]
          pairSlope := ![(-229121894363/3203125000000 : ℚ), (432431836047/4667968750000 : ℚ), (6045743005463/17640625000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/24 : ℚ), (1/56 : ℚ)]
          pairUpper := ![(9/128 : ℚ), (69/256 : ℚ), (167/320 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775639851/1250000000000 : ℚ),(6205118809/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9563578657/1000000000000 : ℚ),(95635786571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(863772821627/5000000000000 : ℚ),(345509128651/2000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-15153558019/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (367011433459/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2204755584297/410000000000000 : ℚ), (9027539152197/2390000000000000 : ℚ), (-833861619809/141125000000000 : ℚ)]
          pairSlope := ![(-53555078513/800781250000 : ℚ), (810457096773/9335937500000 : ℚ), (2926209717963/8820312500000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/24 : ℚ), (1/56 : ℚ)]
          pairUpper := ![(9/128 : ℚ), (69/256 : ℚ), (167/320 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1082397001/2000000000000 : ℚ),(2705992503/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41705844711/5000000000000 : ℚ),(83411689423/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(334455121703/2000000000000 : ℚ),(418068902129/2500000000000 : ℚ)⟩] }
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-3378338746329/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (29606483221821/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(10337756846539/1270000000000000 : ℚ), (1169824611999/730000000000000 : ℚ), (-1261374322540971/7250000000000000 : ℚ)]
            pairSlope := ![(525540583/19843750000 : ℚ), (290031905581/2851562500000 : ℚ), (10819279188613/14160156250000 : ℚ)]
            pairLower := ![(-89/656 : ℚ), (-1/64 : ℚ), (59/224 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (69/256 : ℚ), (171/256 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49681452151/5000000000000 : ℚ),(99362904303/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548268207811/10000000000000 : ℚ),(137067051953/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11367177989/2500000000000 : ℚ),(45468711957/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(17041616949/625000000000 : ℚ),(54533174237/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-1277214597411/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (11074581023957/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(66373872174243/8890000000000000 : ℚ), (1094458691001/730000000000000 : ℚ), (-312680595295307/1812500000000000 : ℚ)]
            pairSlope := ![(3431365048983/138906250000000 : ℚ), (271645571973/2851562500000 : ℚ), (10645700938159/14160156250000 : ℚ)]
            pairLower := ![(-89/656 : ℚ), (-1/64 : ℚ), (59/224 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (69/256 : ℚ), (171/256 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91229614099/10000000000000 : ℚ),(912296141/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503390046543/10000000000000 : ℚ),(31461877909/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20573442367/5000000000000 : ℚ),(8229376947/2000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(255070939379/10000000000000 : ℚ),(12753546969/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-1660676451081/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (18932048440209/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(53127499286391/7775000000000000 : ℚ), (1389166779349/530000000000000 : ℚ), (-127452389670773/615000000000000 : ℚ)]
            pairSlope := ![(-529983358443/242968750000000 : ℚ), (30952649049/530000000000 : ℚ), (634176597223/768750000000 : ℚ)]
            pairLower := ![(-9/56 : ℚ), (-1/24 : ℚ), (19/64 : ℚ)]
            pairUpper := ![(109/704 : ℚ), (59/280 : ℚ), (109/160 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4884342503/1000000000000 : ℚ),(48843425031/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(350593489633/10000000000000 : ℚ),(175296744817/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(71836820561/10000000000000 : ℚ),(35918410281/5000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(3547542370987/10000000000000 : ℚ),(886885592747/2500000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-619632600507/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (1397837337897/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(19377158872539/3110000000000000 : ℚ), (102330060023/42400000000000 : ℚ), (-253336306425527/1230000000000000 : ℚ)]
            pairSlope := ![(-19687733527/9718750000000 : ℚ), (1433120793111/26500000000000 : ℚ), (3125641205557/3843750000000 : ℚ)]
            pairLower := ![(-9/56 : ℚ), (-1/24 : ℚ), (19/64 : ℚ)]
            pairUpper := ![(109/704 : ℚ), (59/280 : ℚ), (109/160 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44259471463/10000000000000 : ℚ),(5532433933/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(317690304067/10000000000000 : ℚ),(79422576017/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(217506847757/625000000000 : ℚ),(3480109564113/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (5/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-11463544943339/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (63896668842447/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(7796967277961/1830000000000000 : ℚ), (-497829665721799/6415000000000000 : ℚ), (-43744120274063/198750000000000 : ℚ)]
            pairSlope := ![(42315890489/714843750000 : ℚ), (35212766684319/80187500000000 : ℚ), (10387190694251/12421875000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (59/280 : ℚ), (71/224 : ℚ)]
            pairUpper := ![(143/640 : ℚ), (67/144 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(337163086567/10000000000000 : ℚ),(42145385821/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118327164523/1000000000000 : ℚ),(1183271645231/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(449498132811/10000000000000 : ℚ),(112374533203/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(87436220321/5000000000000 : ℚ),(174872440643/10000000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-4433082715989/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (24448088928439/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2396053178561/610000000000000 : ℚ), (-971371438113923/12830000000000000 : ℚ), (-1359191733457/6210937500000 : ℚ)]
            pairSlope := ![(131137601/2382812500 : ℚ), (68133691116351/160375000000000 : ℚ), (1023954959699/1242187500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (59/280 : ℚ), (71/224 : ℚ)]
            pairUpper := ![(143/640 : ℚ), (67/144 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158324382713/5000000000000 : ℚ),(316648765427/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(555638384737/5000000000000 : ℚ),(44451070779/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(424402964231/10000000000000 : ℚ),(53050370529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1622479337/100000000000 : ℚ),(162247933701/10000000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-20973311008177/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (93467435864139/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-60305132266577/18270000000000000 : ℚ), (-497829665721799/6415000000000000 : ℚ), (-1236639638014751/2630000000000000 : ℚ)]
            pairSlope := ![(4448277860239/28546875000000 : ℚ), (35212766684319/80187500000000 : ℚ), (12935608662809/10273437500000 : ℚ)]
            pairLower := ![(13/608 : ℚ), (59/280 : ℚ), (437/896 : ℚ)]
            pairUpper := ![(103/320 : ℚ), (67/144 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308431044237/5000000000000 : ℚ),(24674483539/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216359805241/1250000000000 : ℚ),(1730878441929/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9681829/312500000000 : ℚ),(309818529/10000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(89939044853/625000000000 : ℚ),(1439024717649/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(46854959329/1000000000000 : ℚ),(468549593291/10000000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-8201856963633/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (7232947634297/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-445740345887/142734375000000 : ℚ), (-971371438113923/12830000000000000 : ℚ), (-622317160465171/1315000000000000 : ℚ)]
            pairSlope := ![(8407031965153/57093750000000 : ℚ), (68133691116351/160375000000000 : ℚ), (12892749302867/10273437500000 : ℚ)]
            pairLower := ![(13/608 : ℚ), (59/280 : ℚ), (437/896 : ℚ)]
            pairUpper := ![(103/320 : ℚ), (67/144 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(146461731493/2500000000000 : ℚ),(585846925973/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1643851735067/10000000000000 : ℚ),(410962933767/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(255628561/10000000000000 : ℚ),(127814281/5000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(1388279546003/10000000000000 : ℚ),(347069886501/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(110682748787/2500000000000 : ℚ),(442730995149/10000000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-1607393342369/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (51094302438789/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(12877824683749/3510000000000000 : ℚ), (-32815964574037/730000000000000 : ℚ), (-1182739819293/5000000000000 : ℚ)]
            pairSlope := ![(2727277066153/54843750000000 : ℚ), (14774072787301/45625000000000 : ℚ), (45177707353/52490234375 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (49/304 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(269/1312 : ℚ), (61/152 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59095343469/2500000000000 : ℚ),(236381373877/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(946190785903/10000000000000 : ℚ),(59136924119/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4332712011/312500000000 : ℚ),(138646784353/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-3087614096767/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (19421515789951/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2363301167753/702000000000000 : ℚ), (-1982990829127/45625000000000 : ℚ), (-1177015502343/5000000000000 : ℚ)]
            pairSlope := ![(5051319325457/109687500000000 : ℚ), (7086696704463/22812500000000 : ℚ), (2852009784029/3359375000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (49/304 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(269/1312 : ℚ), (61/152 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220543864053/10000000000000 : ℚ),(110271932027/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88279617227/1000000000000 : ℚ),(882796172271/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(128085722877/10000000000000 : ℚ),(64042861439/5000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-14288097856799/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (73401636152439/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13829941616649/29510000000000000 : ℚ), (-32815964574037/730000000000000 : ℚ), (-697586470998511/1430000000000000 : ℚ)]
            pairSlope := ![(864951582747/7204589843750 : ℚ), (14774072787301/45625000000000 : ℚ), (3579697541757/2792968750000 : ℚ)]
            pairLower := ![(1/256 : ℚ), (49/304 : ℚ), (257/512 : ℚ)]
            pairUpper := ![(187/656 : ℚ), (61/152 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420238172257/10000000000000 : ℚ),(210119086129/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679644779189/5000000000000 : ℚ),(1359289558379/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(98311/312500000000 : ℚ),(3145953/10000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(311043073053/2000000000000 : ℚ),(777607682633/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21096576689/625000000000 : ℚ),(13501809081/400000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-5547952198471/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (28199657754477/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1299045301647/2951000000000000 : ℚ), (-1982990829127/45625000000000 : ℚ), (-351235626480831/715000000000000 : ℚ)]
            pairSlope := ![(3249372187339/28818359375000 : ℚ), (7086696704463/22812500000000 : ℚ), (1784695160161/1396484375000 : ℚ)]
            pairLower := ![(1/256 : ℚ), (49/304 : ℚ), (257/512 : ℚ)]
            pairUpper := ![(187/656 : ℚ), (61/152 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(396282299889/10000000000000 : ℚ),(39628229989/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1281802625203/10000000000000 : ℚ),(320450656301/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(476837/2000000000000 : ℚ),(1192093/5000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(1502531883643/10000000000000 : ℚ),(375632970911/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(317014304901/10000000000000 : ℚ),(158507152451/5000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-5461880360231/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (40063797529029/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(879963463469/190000000000000 : ℚ), (-32270864926883/1090000000000000 : ℚ), (-426473100643691/4940000000000000 : ℚ)]
          pairSlope := ![(24168586513/371093750000 : ℚ), (1207219335087/4257812500000 : ℚ), (17582686759267/30875000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/96 : ℚ), (37/224 : ℚ)]
          pairUpper := ![(15/64 : ℚ), (51/128 : ℚ), (97/160 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32128708001/2000000000000 : ℚ),(80321770003/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(741922176463/10000000000000 : ℚ),(46370136029/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(2589165010131/10000000000000 : ℚ),(647291252533/2500000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-2083370676699/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (15120156247361/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(813385850771/190000000000000 : ℚ), (-3107407624079/109000000000000 : ℚ), (-419158138464753/4940000000000000 : ℚ)]
          pairSlope := ![(180153103313/2968750000000 : ℚ), (115542706557/425781250000 : ℚ), (3436282452463/6175000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/96 : ℚ), (37/224 : ℚ)]
          pairUpper := ![(15/64 : ℚ), (51/128 : ℚ), (97/160 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148812191191/10000000000000 : ℚ),(18601523899/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27491193177/400000000000 : ℚ),(343639914713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1262589930141/5000000000000 : ℚ),(2525179860283/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-14900593060509/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (75367367510031/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-49889600379279/8110000000000000 : ℚ), (-24441823274489/670000000000000 : ℚ), (-957048650368361/3160000000000000 : ℚ)]
            pairSlope := ![(2861942021909/15839843750000 : ℚ), (787205227811/2617187500000 : ℚ), (24633884630509/24687500000000 : ℚ)]
            pairLower := ![(91/2624 : ℚ), (35/256 : ℚ), (335/896 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (51/128 : ℚ), (93/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27390796067/625000000000 : ℚ),(438252737073/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697845995463/5000000000000 : ℚ),(1395691990927/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(571714781/5000000000000 : ℚ),(1143429563/10000000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(87760555981/1250000000000 : ℚ),(702084447849/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-5790278133091/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (28977373573137/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11850424852321/2027500000000000 : ℚ), (-11789114822503/335000000000000 : ℚ), (-47829072857453/158000000000000 : ℚ)]
            pairSlope := ![(4341994755059/25343750000000 : ℚ), (188528793157/654296875000 : ℚ), (190637502587/192871093750 : ℚ)]
            pairLower := ![(91/2624 : ℚ), (35/256 : ℚ), (335/896 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (51/128 : ℚ), (93/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(413591295219/10000000000000 : ℚ),(20679564761/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1317153344233/10000000000000 : ℚ),(658576672117/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19330509/200000000000 : ℚ),(966525451/10000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(41774014209/625000000000 : ℚ),(133676845469/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-10817678375387/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (61605725339457/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13183435877899/7160000000000000 : ℚ), (-27469679516477/1130000000000000 : ℚ), (-727733716559497/2145000000000000 : ℚ)]
            pairSlope := ![(30907718856707/223750000000000 : ℚ), (837977569623/3531250000000 : ℚ), (707821249859/670312500000 : ℚ)]
            pairLower := ![(3/224 : ℚ), (11/96 : ℚ), (103/256 : ℚ)]
            pairUpper := ![(107/352 : ℚ), (7/20 : ℚ), (59/80 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(318167011039/10000000000000 : ℚ),(1988543819/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228169353109/2000000000000 : ℚ),(570423382773/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43805409/5000000000000 : ℚ),(87610819/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(427939726419/5000000000000 : ℚ),(855879452839/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(401486557009/10000000000000 : ℚ),(40148655701/1000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-835765752757/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (23546230325761/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2486067946551/1432000000000000 : ℚ), (-5262877674153/226000000000000 : ℚ), (-24287072759817/71500000000000 : ℚ)]
            pairSlope := ![(29122101375983/223750000000000 : ℚ), (318941113983/1412500000000 : ℚ), (292565827661/279296875000 : ℚ)]
            pairLower := ![(3/224 : ℚ), (11/96 : ℚ), (103/256 : ℚ)]
            pairUpper := ![(107/352 : ℚ), (7/20 : ℚ), (59/80 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7462194221/250000000000 : ℚ),(298487768841/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8562265573/80000000000 : ℚ),(535141598313/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(70615721/10000000000000 : ℚ),(35307861/5000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(756559449/20000000000 : ℚ),(378279724501/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (5/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-611971510649/8000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (76630864356153/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(168033876577789/28270000000000000 : ℚ), (-79362373792909/5630000000000000 : ℚ), (-426883579282793/602500000000000 : ℚ)]
          pairSlope := ![(2346262055647/22085937500000 : ℚ), (36702295269507/175937500000000 : ℚ), (7540157873577/4707031250000 : ℚ)]
          pairLower := ![(-1/19 : ℚ), (1/14 : ℚ), (67/112 : ℚ)]
          pairUpper := ![(379/1280 : ℚ), (101/288 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224989525973/5000000000000 : ℚ),(449979051947/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1419090080669/10000000000000 : ℚ),(141909008067/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(2497544908731/10000000000000 : ℚ),(624386227183/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(14959564141/400000000000 : ℚ),(186994551763/5000000000000 : ℚ)⟩, ⟨(590619786477/10000000000000 : ℚ),(295309893239/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-5948116261721/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (235820604767/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(157454180571631/28270000000000000 : ℚ), (-37862093401453/2815000000000000 : ℚ), (-432713317344889/602500000000000 : ℚ)]
          pairSlope := ![(2209479279641/22085937500000 : ℚ), (3486567006279/17593750000000 : ℚ), (472903078858/294189453125 : ℚ)]
          pairLower := ![(-1/19 : ℚ), (1/14 : ℚ), (67/112 : ℚ)]
          pairUpper := ![(379/1280 : ℚ), (101/288 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13277045227/312500000000 : ℚ),(84973089453/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334972449953/2500000000000 : ℚ),(1339889799813/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(2434199366619/10000000000000 : ℚ),(121709968331/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(351909029909/10000000000000 : ℚ),(35190902991/1000000000000 : ℚ)⟩, ⟨(560472665307/10000000000000 : ℚ),(140118166327/2500000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-8985358478029/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (54811763205381/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6586894575597/3053000000000000 : ℚ), (1169824611999/730000000000000 : ℚ), (-407335810843721/867500000000000 : ℚ)]
            pairSlope := ![(5942058033971/59628906250000 : ℚ), (290031905581/2851562500000 : ℚ), (525165841403/423583984375 : ℚ)]
            pairLower := ![(-7/328 : ℚ), (-1/64 : ℚ), (57/112 : ℚ)]
            pairUpper := ![(69/256 : ℚ), (69/256 : ℚ), (769/1024 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33034406169/1250000000000 : ℚ),(264275249353/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1015032651951/10000000000000 : ℚ),(63439540747/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(308251593/10000000000000 : ℚ),(154125797/5000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(184608301203/400000000000 : ℚ),(1153801882519/2500000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-3459101860099/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (20877645438199/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(61592224941237/30530000000000000 : ℚ), (1094458691001/730000000000000 : ℚ), (-4097960797492791/8675000000000000 : ℚ)]
            pairSlope := ![(11131465399649/119257812500000 : ℚ), (271645571973/2851562500000 : ℚ), (20922582016833/16943359375000 : ℚ)]
            pairLower := ![(-7/328 : ℚ), (-1/64 : ℚ), (57/112 : ℚ)]
            pairUpper := ![(69/256 : ℚ), (69/256 : ℚ), (769/1024 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247078704291/10000000000000 : ℚ),(61769676073/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(474491941777/5000000000000 : ℚ),(189796776711/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(31788977/1250000000000 : ℚ),(254311817/10000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1137398267429/2500000000000 : ℚ),(4549593069717/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-14787006122343/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (75005117731341/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10740848395279/1750000000000000 : ℚ), (1169824611999/730000000000000 : ℚ), (-2609993227486039/3625000000000000 : ℚ)]
            pairSlope := ![(2390051953403/13671875000000 : ℚ), (290031905581/2851562500000 : ℚ), (22624868311339/14160156250000 : ℚ)]
            pairLower := ![(47/1312 : ℚ), (-1/64 : ℚ), (283/448 : ℚ)]
            pairUpper := ![(43/128 : ℚ), (69/256 : ℚ), (427/512 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(434911944773/10000000000000 : ℚ),(217455972387/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1388983661691/10000000000000 : ℚ),(347245915423/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(624040629/5000000000000 : ℚ),(1248081259/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(115726476233/400000000000 : ℚ),(1446580952913/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(3062642975151/5000000000000 : ℚ),(6125285950303/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-5745324741643/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (28834008888597/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7646420931739/1312500000000000 : ℚ), (1094458691001/730000000000000 : ℚ), (-2645514542339901/3625000000000000 : ℚ)]
            pairSlope := ![(6791268439117/41015625000000 : ℚ), (271645571973/2851562500000 : ℚ), (22697269838901/14160156250000 : ℚ)]
            pairLower := ![(47/1312 : ℚ), (-1/64 : ℚ), (283/448 : ℚ)]
            pairUpper := ![(43/128 : ℚ), (69/256 : ℚ), (427/512 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410380338687/10000000000000 : ℚ),(801524099/19531250000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1310636767663/10000000000000 : ℚ),(81914797979/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1056698431/10000000000000 : ℚ),(16510913/156250000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2827470999509/10000000000000 : ℚ),(282747099951/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(758742264919/1250000000000 : ℚ),(6069938119353/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-34349215105911/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (127514145205521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-139446008692297/4788750000000000 : ℚ), (-497829665721799/6415000000000000 : ℚ), (-433196093098381/520000000000000 : ℚ)]
          pairSlope := ![(17862386459071/59859375000000 : ℚ), (35212766684319/80187500000000 : ℚ), (2854535721737/1625000000000 : ℚ)]
          pairLower := ![(2/19 : ℚ), (59/280 : ℚ), (295/448 : ℚ)]
          pairUpper := ![(269/640 : ℚ), (67/144 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40410841301/400000000000 : ℚ),(505135516263/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2361373059361/10000000000000 : ℚ),(1180686529681/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(3236449279871/10000000000000 : ℚ),(25284759999/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(240760499083/2500000000000 : ℚ),(963041996333/10000000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-13555938852033/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (49791011585447/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-358585362937157/12770000000000000 : ℚ), (-971371438113923/12830000000000000 : ℚ), (-880629060589097/1040000000000000 : ℚ)]
          pairSlope := ![(228435881337/798125000000 : ℚ), (68133691116351/160375000000000 : ℚ), (28718058691161/16250000000000 : ℚ)]
          pairLower := ![(2/19 : ℚ), (59/280 : ℚ), (295/448 : ℚ)]
          pairUpper := ![(269/640 : ℚ), (67/144 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242070336643/2500000000000 : ℚ),(968281346573/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1131613899669/5000000000000 : ℚ),(2263227799339/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(3169538310121/10000000000000 : ℚ),(1584769155061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(922197289783/10000000000000 : ℚ),(115274661223/1250000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
      (.split 0 (9/16 : ℚ)
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-27172587784913/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (110019837090429/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-355436938062283/8450000000000000 : ℚ), (-21607777073823/530000000000000 : ℚ), (-2669361874871379/4430000000000000 : ℚ)]
              pairSlope := ![(10390715945019/33007812500000 : ℚ), (387000517291/1242187500000 : ℚ), (775152182532/540771484375 : ℚ)]
              pairLower := ![(133/864 : ℚ), (3/20 : ℚ), (261/448 : ℚ)]
              pairUpper := ![(51/128 : ℚ), (51/128 : ℚ), (2635/3328 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(399596879189/5000000000000 : ℚ),(799193758379/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2037404390563/10000000000000 : ℚ),(509351097641/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3996615269/625000000000 : ℚ),(12789168861/2000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(1162649305051/5000000000000 : ℚ),(2325298610103/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(2661844735003/5000000000000 : ℚ),(5323689470007/10000000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-10677236474923/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (42773881390691/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-17167943881919/422500000000000 : ℚ), (-4173375067817/106000000000000 : ℚ), (-14833740837986453/24365000000000000 : ℚ)]
              pairSlope := ![(1992350818863/6601562500000 : ℚ), (247303546957/828125000000 : ℚ), (136435172153371/95175781250000 : ℚ)]
              pairLower := ![(133/864 : ℚ), (3/20 : ℚ), (261/448 : ℚ)]
              pairUpper := ![(51/128 : ℚ), (51/128 : ℚ), (2635/3328 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(762659748207/10000000000000 : ℚ),(47666234263/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97213366797/500000000000 : ℚ),(1944267335941/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(58234348459/10000000000000 : ℚ),(2911717423/500000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(452664933449/2000000000000 : ℚ),(1131662333623/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(5261899879407/10000000000000 : ℚ),(328868742463/625000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-36728935171127/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (133007229360081/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-311196282421231/4235000000000000 : ℚ), (-21607777073823/530000000000000 : ℚ), (-34105949842117937/40590000000000000 : ℚ)]
              pairSlope := ![(27959271972363/66171875000000 : ℚ), (387000517291/1242187500000 : ℚ), (55536638904019/31710937500000 : ℚ)]
              pairLower := ![(719/3456 : ℚ), (3/20 : ℚ), (1231/1792 : ℚ)]
              pairUpper := ![(29/64 : ℚ), (51/128 : ℚ), (1433/1664 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1080262799149/10000000000000 : ℚ),(21605255983/200000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2463096840001/10000000000000 : ℚ),(1231548420001/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(72108909383/5000000000000 : ℚ),(144217818767/10000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(3628140765121/10000000000000 : ℚ),(1814070382561/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(3339802220583/5000000000000 : ℚ),(6679604441167/10000000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-580523552561/3200000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (52000385656241/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-151631618175491/2117500000000000 : ℚ), (-4173375067817/106000000000000 : ℚ), (-8666000519221849/10147500000000000 : ℚ)]
              pairSlope := ![(27017148982311/66171875000000 : ℚ), (247303546957/828125000000 : ℚ), (279298911286213/158554687500000 : ℚ)]
              pairLower := ![(719/3456 : ℚ), (3/20 : ℚ), (1231/1792 : ℚ)]
              pairUpper := ![(29/64 : ℚ), (51/128 : ℚ), (1433/1664 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1036649201/10000000000 : ℚ),(1036649201001/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(472730778693/2000000000000 : ℚ),(1181826946733/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(8333102003/625000000000 : ℚ),(133329632049/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(1780328463293/5000000000000 : ℚ),(3560656926587/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(6629875731929/10000000000000 : ℚ),(662987573193/1000000000000 : ℚ)⟩] }
          )
        )
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-4585597644047/40000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (98861304339153/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-553069393447827/17442500000000000 : ℚ), (-268076388800413/8110000000000000 : ℚ), (-8371388546225287/13550000000000000 : ℚ)]
              pairSlope := ![(148478270732539/545078125000000 : ℚ), (43675095448683/158398437500000 : ℚ), (38483690685661/26464843750000 : ℚ)]
              pairLower := ![(173/1312 : ℚ), (35/256 : ℚ), (123/208 : ℚ)]
              pairUpper := ![(263/704 : ℚ), (25/67 : ℚ), (407/512 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674352594711/10000000000000 : ℚ),(84294074339/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1830764895169/10000000000000 : ℚ),(183076489517/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(42102038479/10000000000000 : ℚ),(526275481/125000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(242087740209/1000000000000 : ℚ),(2420877402091/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(700542263457/10000000000000 : ℚ),(350271131729/5000000000000 : ℚ)⟩, ⟨(87286296917/1250000000000 : ℚ),(698290375337/10000000000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-8981064003391/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (38314925011781/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-2127929426842217/69770000000000000 : ℚ), (-51590499286089/1622000000000000 : ℚ), (-8461800947866897/13550000000000000 : ℚ)]
              pairSlope := ![(56721632629211/218031250000000 : ℚ), (41719471628541/158398437500000 : ℚ), (2406338905451/1654052734375 : ℚ)]
              pairLower := ![(173/1312 : ℚ), (35/256 : ℚ), (123/208 : ℚ)]
              pairUpper := ![(263/704 : ℚ), (25/67 : ℚ), (407/512 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(641504571669/10000000000000 : ℚ),(64150457167/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348317500107/2000000000000 : ℚ),(217698437567/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(9511494167/2500000000000 : ℚ),(38045976669/10000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(117905724063/500000000000 : ℚ),(2358114481261/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(666888910473/10000000000000 : ℚ),(333444455237/5000000000000 : ℚ)⟩, ⟨(83088195943/1250000000000 : ℚ),(132941113509/2000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-30705037883639/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (118820364454053/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-7825509988356911/140190000000000000 : ℚ), (-268076388800413/8110000000000000 : ℚ), (-4823488318290643/5650000000000000 : ℚ)]
              pairSlope := ![(398411533402553/1095234375000000 : ℚ), (43675095448683/158398437500000 : ℚ), (39015403747463/22070312500000 : ℚ)]
              pairLower := ![(947/5248 : ℚ), (35/256 : ℚ), (577/832 : ℚ)]
              pairUpper := ![(149/352 : ℚ), (25/67 : ℚ), (221/256 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(903089349517/10000000000000 : ℚ),(451544674759/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2200377119519/10000000000000 : ℚ),(13752356997/62500000000 : ℚ)⟩]
              lowerPowers := ![⟨(98211334459/10000000000000 : ℚ),(4910566723/500000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(186128003481/500000000000 : ℚ),(3722560069621/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(490803597831/5000000000000 : ℚ),(981607195663/10000000000000 : ℚ)⟩, ⟨(87286296917/1250000000000 : ℚ),(698290375337/10000000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-12092620847297/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (9260010450559/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1898052173966743/35047500000000000 : ℚ), (-51590499286089/1622000000000000 : ℚ), (-2451883347600499/2825000000000000 : ℚ)]
              pairSlope := ![(76683952824677/219046875000000 : ℚ), (41719471628541/158398437500000 : ℚ), (19626380443059/11035156250000 : ℚ)]
              pairLower := ![(947/5248 : ℚ), (35/256 : ℚ), (577/832 : ℚ)]
              pairUpper := ![(149/352 : ℚ), (25/67 : ℚ), (221/256 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215939657987/2500000000000 : ℚ),(863758631949/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(263068478709/1250000000000 : ℚ),(2104547829673/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(22538210379/2500000000000 : ℚ),(90152841517/10000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(731011711029/2000000000000 : ℚ),(1827529277573/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(940307529151/10000000000000 : ℚ),(14692305143/156250000000 : ℚ)⟩, ⟨(83088195943/1250000000000 : ℚ),(132941113509/2000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (3/4 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-33456920081201/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (25083674254557/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-825602327300117/39810000000000000 : ℚ), (-207743824160023/9502000000000000 : ℚ), (-591049991761/468750000000 : ℚ)]
          pairSlope := ![(34173837175187/124406250000000 : ℚ), (342601817200137/1484687500000000 : ℚ), (1059799991761/468750000000 : ℚ)]
          pairLower := ![(47/592 : ℚ), (7/67 : ℚ), (179/224 : ℚ)]
          pairUpper := ![(133/320 : ℚ), (101/288 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98402706121/1000000000000 : ℚ),(984027061211/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2322562430977/10000000000000 : ℚ),(1161281215489/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5350145741/5000000000000 : ℚ),(10700291483/10000000000000 : ℚ)⟩, ⟨(11228784449/5000000000000 : ℚ),(22457568899/10000000000000 : ℚ)⟩, ⟨(5458000035309/10000000000000 : ℚ),(545800003531/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩, ⟨(590619786477/10000000000000 : ℚ),(295309893239/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-13197359884937/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (48948801180037/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-132357785024121/6635000000000000 : ℚ), (-497086097469/23755000000000 : ℚ), (-6052503734719/4687500000000 : ℚ)]
          pairSlope := ![(5456034037837/20734375000000 : ℚ), (81467327847393/371171875000000 : ℚ), (10740003734719/4687500000000 : ℚ)]
          pairLower := ![(47/592 : ℚ), (7/67 : ℚ), (179/224 : ℚ)]
          pairUpper := ![(133/320 : ℚ), (101/288 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117833570401/1250000000000 : ℚ),(942668563209/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2224945508183/10000000000000 : ℚ),(278118188523/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9427236793/10000000000000 : ℚ),(4713618397/5000000000000 : ℚ)⟩, ⟨(20059213583/10000000000000 : ℚ),(1253700849/625000000000 : ℚ)⟩, ⟨(1349285314137/2500000000000 : ℚ),(5397141256549/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩, ⟨(560472665307/10000000000000 : ℚ),(140118166327/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-25125493360689/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (104725697802561/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25123201734313/2662000000000000 : ℚ), (-7239473609227/620000000000000 : ℚ), (-87054937041/68750000000 : ℚ)]
          pairSlope := ![(349841985083361/1663750000000000 : ℚ), (10833453703443/62000000000000 : ℚ), (155804937041/68750000000 : ℚ)]
          pairLower := ![(7/152 : ℚ), (1/14 : ℚ), (667/832 : ℚ)]
          pairUpper := ![(10/27 : ℚ), (23/74 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(369492549421/5000000000000 : ℚ),(738985098843/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1939364774121/10000000000000 : ℚ),(969682387061/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2459161327/10000000000000 : ℚ),(153697583/625000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(1376406704031/2500000000000 : ℚ),(44045014529/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(42775771789/625000000000 : ℚ),(5475298789/80000000000 : ℚ)⟩, ⟨(213161868429/5000000000000 : ℚ),(426323736859/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-9858538250327/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (40656593985909/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-23976409610689/2662000000000000 : ℚ), (-1717974239311/155000000000000 : ℚ), (-759824571641/585937500000 : ℚ)]
          pairSlope := ![(5203298749689/25996093750000 : ℚ), (1279067208629/7750000000000 : ℚ), (1345762071641/585937500000 : ℚ)]
          pairLower := ![(7/152 : ℚ), (1/14 : ℚ), (667/832 : ℚ)]
          pairUpper := ![(10/27 : ℚ), (23/74 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(704181303593/10000000000000 : ℚ),(352090651797/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1848026999359/10000000000000 : ℚ),(5775084373/31250000000 : ℚ)⟩]
          lowerPowers := ![⟨(263548019/1250000000000 : ℚ),(2108384153/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(5445112988291/10000000000000 : ℚ),(1361278247073/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(81406608443/1250000000000 : ℚ),(130250573509/2000000000000 : ℚ)⟩, ⟨(402128005457/10000000000000 : ℚ),(201064002729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-10423940701363/40000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (165796332768963/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-100187088548287/1252500000000000 : ℚ), (-497829665721799/6415000000000000 : ℚ), (-15825126830567/11953125000000 : ℚ)]
        pairSlope := ![(117877138993/244628906250 : ℚ), (35212766684319/80187500000000 : ℚ), (27778251830567/11953125000000 : ℚ)]
        pairLower := ![(115/608 : ℚ), (59/280 : ℚ), (743/896 : ℚ)]
        pairUpper := ![(83/160 : ℚ), (67/144 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1532932456081/10000000000000 : ℚ),(766466228041/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(767575614671/2500000000000 : ℚ),(614060491737/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(111517880051/10000000000000 : ℚ),(27879470013/2500000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(3015839154959/5000000000000 : ℚ),(6031678309919/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-4145702598189/16000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (2609641952709/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-783993334677961/10020000000000000 : ℚ), (-971371438113923/12830000000000000 : ℚ), (-5406190475921/3984375000000 : ℚ)]
        pairSlope := ![(5860639282159/12525000000000 : ℚ), (68133691116351/160375000000000 : ℚ), (9390565475921/3984375000000 : ℚ)]
        pairLower := ![(115/608 : ℚ), (59/280 : ℚ), (743/896 : ℚ)]
        pairUpper := ![(83/160 : ℚ), (67/144 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74030403539/500000000000 : ℚ),(1480608070781/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2965502218987/10000000000000 : ℚ),(741375554747/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(51304353853/5000000000000 : ℚ),(102608707707/10000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(597547193889/1000000000000 : ℚ),(5975471938891/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (-1/16 : ℚ)
private def cell1011RightLower : Fin 4 → ℚ := Function.update cell101RightLower 2 (-1/16 : ℚ)

private def cell10110Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-25872146599779/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (106674547064931/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-31584435343309/890000000000000 : ℚ), (0 : ℚ), (-3534353611866781/3415000000000000 : ℚ)]
          pairSlope := ![(52309566333/173828125000 : ℚ), (3022549386/28076171875 : ℚ), (1062485778081/533593750000 : ℚ)]
          pairLower := ![(19/144 : ℚ), (0 : ℚ), (169/224 : ℚ)]
          pairUpper := ![(103/256 : ℚ), (69/256 : ℚ), (6095/6656 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(760945488227/10000000000000 : ℚ),(190236372057/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(493863643819/2500000000000 : ℚ),(1975454575277/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21087543829/5000000000000 : ℚ),(42175087659/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(934661703917/2000000000000 : ℚ),(2336654259793/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(427939726419/5000000000000 : ℚ),(855879452839/10000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(788411718961/1000000000000 : ℚ),(7884117189611/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-10157010630407/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (41435640218071/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-213277594776149/6230000000000000 : ℚ), (0 : ℚ), (-39663742036772431/37565000000000000 : ℚ)]
          pairSlope := ![(7017102408123/24335937500000 : ℚ), (45292244651/449218750000 : ℚ), (73745222087719/36684570312500 : ℚ)]
          pairLower := ![(19/144 : ℚ), (0 : ℚ), (169/224 : ℚ)]
          pairUpper := ![(103/256 : ℚ), (69/256 : ℚ), (6095/6656 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(725500759313/10000000000000 : ℚ),(362750379657/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188343819173/1000000000000 : ℚ),(1883438191731/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9528302973/2500000000000 : ℚ),(38113211893/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(4607935456369/10000000000000 : ℚ),(460793545637/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1569896736001/2000000000000 : ℚ),(3924741840003/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-37161110856133/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (133990493261823/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16903877520719/236000000000000 : ℚ), (0 : ℚ), (-12258087193509/8593750000000 : ℚ)]
          pairSlope := ![(15804889365789/36875000000000 : ℚ), (3022549386/28076171875 : ℚ), (20851837193509/8593750000000 : ℚ)]
          pairLower := ![(169/864 : ℚ), (0 : ℚ), (393/448 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (69/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(273243462177/2500000000000 : ℚ),(1092973848709/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1240652715387/5000000000000 : ℚ),(99252217231/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24419512713/2000000000000 : ℚ),(61048781783/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1755291528803/2500000000000 : ℚ),(7021166115213/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-14687040205401/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (52396150888631/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-10299401555263/147500000000000 : ℚ), (0 : ℚ), (-12578915680229/8593750000000 : ℚ)]
          pairSlope := ![(7642595753271/18437500000000 : ℚ), (45292244651/449218750000 : ℚ), (21172665680229/8593750000000 : ℚ)]
          pairLower := ![(169/864 : ℚ), (0 : ℚ), (393/448 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (69/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32783571887/312500000000 : ℚ),(209814860077/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238164322221/1000000000000 : ℚ),(2381643222211/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56265949257/5000000000000 : ℚ),(22506379703/2000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1743833368563/2500000000000 : ℚ),(6975333474253/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-19444937081603/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (89119022174109/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1532043030385437/77095000000000000 : ℚ), (1415759817961/1091000000000000 : ℚ), (-5479983095191159/5237500000000000 : ℚ)]
          pairSlope := ![(278674238585589/1204609375000000 : ℚ), (2802534935277/34093750000000 : ℚ), (20500226462157/10229492187500 : ℚ)]
          pairLower := ![(61/656 : ℚ), (-1/64 : ℚ), (79/104 : ℚ)]
          pairUpper := ![(507/1408 : ℚ), (16/67 : ℚ), (939/1024 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(571909914163/10000000000000 : ℚ),(142977478541/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1650352262483/10000000000000 : ℚ),(412588065621/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16396463561/10000000000000 : ℚ),(8198231781/5000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(4759958106139/10000000000000 : ℚ),(237997905307/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1585748579/25000000000 : ℚ),(634299431601/10000000000000 : ℚ)⟩, ⟨(209277233629/10000000000000 : ℚ),(20927723363/1000000000000 : ℚ)⟩, ⟨(7913839100317/10000000000000 : ℚ),(3956919550159/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-7593521194921/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (34433952998687/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1466363813799077/77095000000000000 : ℚ), (13163146098523/10910000000000000 : ℚ), (-2236726024044571/2095000000000000 : ℚ)]
          pairSlope := ![(265259371540603/1204609375000000 : ℚ), (652271581781/8523437500000 : ℚ), (2070025168237/1022949218750 : ℚ)]
          pairLower := ![(61/656 : ℚ), (-1/64 : ℚ), (79/104 : ℚ)]
          pairUpper := ![(507/1408 : ℚ), (16/67 : ℚ), (939/1024 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67799296383/1250000000000 : ℚ),(108478874213/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(782589840879/5000000000000 : ℚ),(1565179681759/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14560339049/10000000000000 : ℚ),(291206781/200000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4694969961389/10000000000000 : ℚ),(469496996139/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(301359295401/5000000000000 : ℚ),(602718590803/10000000000000 : ℚ)⟩, ⟨(24351978849/1250000000000 : ℚ),(194815830793/10000000000000 : ℚ)⟩, ⟨(7879624066369/10000000000000 : ℚ),(787962406637/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-28022841029833/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (112175024745969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1726003641364743/39010000000000000 : ℚ), (1415759817961/1091000000000000 : ℚ), (-22374478277111/15625000000000 : ℚ)]
          pairSlope := ![(101940631621169/304765625000000 : ℚ), (2802534935277/34093750000000 : ℚ), (37999478277111/15625000000000 : ℚ)]
          pairLower := ![(197/1312 : ℚ), (-1/64 : ℚ), (183/208 : ℚ)]
          pairUpper := ![(37/88 : ℚ), (16/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412100603379/5000000000000 : ℚ),(824201206759/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2077315273073/10000000000000 : ℚ),(1038657636537/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3736951603/625000000000 : ℚ),(59791225649/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1769240802363/2500000000000 : ℚ),(7076963209453/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(240980249031/2500000000000 : ℚ),(7711367969/80000000000 : ℚ)⟩, ⟨(209277233629/10000000000000 : ℚ),(20927723363/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-11017620861209/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (43636673545663/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1670262588109317/39010000000000000 : ℚ), (13163146098523/10910000000000000 : ℚ), (-4592327759869/3125000000000 : ℚ)]
          pairSlope := ![(78354168348841/243812500000000 : ℚ), (652271581781/8523437500000 : ℚ), (7717327759869/3125000000000 : ℚ)]
          pairLower := ![(197/1312 : ℚ), (-1/64 : ℚ), (183/208 : ℚ)]
          pairUpper := ![(37/88 : ℚ), (16/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6148225927/78125000000 : ℚ),(786972918657/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(991742580583/5000000000000 : ℚ),(1983485161167/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54383114467/10000000000000 : ℚ),(13595778617/2500000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3515898507717/5000000000000 : ℚ),(1406359403087/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(461527301961/5000000000000 : ℚ),(923054603923/10000000000000 : ℚ)⟩, ⟨(24351978849/1250000000000 : ℚ),(194815830793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10110Data) reserveBounds (by decide +kernel)

private def cell10111Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-55293022814797/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (172082419329861/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-40888824619469/322000000000000 : ℚ), (-372616381199917/6554000000000000 : ℚ), (-1065928836639/830078125000 : ℚ)]
          pairSlope := ![(14768792485803/25156250000000 : ℚ), (11261966968401/32001953125000 : ℚ), (1896006961639/830078125000 : ℚ)]
          pairLower := ![(151/576 : ℚ), (25/127 : ℚ), (363/448 : ℚ)]
          pairUpper := ![(13/24 : ℚ), (51/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203283172113/1250000000000 : ℚ),(325253075381/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3186711469071/10000000000000 : ℚ),(199169466817/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(269213635251/10000000000000 : ℚ),(67303408813/2500000000000 : ℚ)⟩, ⟨(62106632397/5000000000000 : ℚ),(24842652959/2000000000000 : ℚ)⟩, ⟨(5666269801967/10000000000000 : ℚ),(354141862623/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-4402931014669/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (2711551449167/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28739253623859/230000000000000 : ℚ), (-451479933240113/8192500000000000 : ℚ), (-17469919518433/13281250000000 : ℚ)]
          pairSlope := ![(2058093829233/3593750000000 : ℚ), (43283110399951/128007812500000 : ℚ), (30751169518433/13281250000000 : ℚ)]
          pairLower := ![(151/576 : ℚ), (25/127 : ℚ), (363/448 : ℚ)]
          pairUpper := ![(13/24 : ℚ), (51/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78623768119/500000000000 : ℚ),(1572475362381/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1540654232481/5000000000000 : ℚ),(3081308464963/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(50356411207/2000000000000 : ℚ),(62945514009/2500000000000 : ℚ)⟩, ⟨(114518273323/10000000000000 : ℚ),(28629568331/2500000000000 : ℚ)⟩, ⟨(140174394577/250000000000 : ℚ),(5606975783081/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-53974620300607/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (169487440217577/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2227785497033449/15185000000000000 : ℚ), (-8704048074397/250000000000000 : ℚ), (-9092386724741/7304687500000 : ℚ)]
          pairSlope := ![(302198012985817/474531250000000 : ℚ), (1699122480387/6250000000000 : ℚ), (16397074224741/7304687500000 : ℚ)]
          pairLower := ![(3047/10816 : ℚ), (3/20 : ℚ), (709/896 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (43/120 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1587488832369/10000000000000 : ℚ),(158748883237/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125546252013/400000000000 : ℚ),(1569328150163/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40868209141/1250000000000 : ℚ),(326945673129/10000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(5315121650073/10000000000000 : ℚ),(2657560825037/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(125200326489/2000000000000 : ℚ),(313000816223/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-21480137664339/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (66736709162497/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2197450459949831/15185000000000000 : ℚ), (-8372449062191/250000000000000 : ℚ), (-18617701337161/14609375000000 : ℚ)]
          pairSlope := ![(73863173283029/118632812500000 : ℚ), (1621372419861/6250000000000 : ℚ), (33227076337161/14609375000000 : ℚ)]
          pairLower := ![(3047/10816 : ℚ), (3/20 : ℚ), (709/896 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (43/120 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1534295547451/10000000000000 : ℚ),(383573886863/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3033486780113/10000000000000 : ℚ),(1516743390057/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(306878090357/10000000000000 : ℚ),(153439045179/5000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(328329675561/625000000000 : ℚ),(5253274808977/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(118937778313/2000000000000 : ℚ),(297344445783/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-45689523735889/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (152605208828367/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4684676474540201/48588400000000000 : ℚ), (-23726792495839/530000000000000 : ℚ), (-31291393430441/24238281250000 : ℚ)]
          pairSlope := ![(9538991414128137/18979843750000000 : ℚ), (40693242200429/132500000000000 : ℚ), (55529674680441/24238281250000 : ℚ)]
          pairLower := ![(601/2624 : ℚ), (47/268 : ℚ), (5415/6656 : ℚ)]
          pairUpper := ![(85/169 : ℚ), (25/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(671904760821/5000000000000 : ℚ),(1343809521643/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282602238571/1000000000000 : ℚ),(2826022385711/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(186964318791/10000000000000 : ℚ),(23370539849/1250000000000 : ℚ)⟩, ⟨(90928551449/10000000000000 : ℚ),(1818571029/200000000000 : ℚ)⟩, ⟨(2864243281521/5000000000000 : ℚ),(5728486563043/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(24431887671/156250000000 : ℚ),(312728162189/2000000000000 : ℚ)⟩, ⟨(87286296917/1250000000000 : ℚ),(698290375337/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-18126913213567/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (59904077464979/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-114714804069022641/1214710000000000000 : ℚ), (-4581259888403/106000000000000 : ℚ), (-256446204019/193906250000 : ℚ)]
          pairSlope := ![(1158131499711173/2372480468750000 : ℚ), (38950915329673/132500000000000 : ℚ), (450352454019/193906250000 : ℚ)]
          pairLower := ![(601/2624 : ℚ), (47/268 : ℚ), (5415/6656 : ℚ)]
          pairUpper := ![(85/169 : ℚ), (25/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1294779515253/10000000000000 : ℚ),(647389757627/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(680728153011/2500000000000 : ℚ),(544582522409/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21710222609/1250000000000 : ℚ),(173681780873/10000000000000 : ℚ)⟩, ⟨(3333944893/400000000000 : ℚ),(41674311163/5000000000000 : ℚ)⟩, ⟨(1417421985531/2500000000000 : ℚ),(45357503537/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(94426441923/625000000000 : ℚ),(1510823070769/10000000000000 : ℚ)⟩, ⟨(83088195943/1250000000000 : ℚ),(132941113509/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-39263402155867/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (138714434528049/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-192525812371483/1990000000000000 : ℚ), (-234574989300937/8203750000000000 : ℚ), (-604654297317619/537187500000000 : ℚ)]
            pairSlope := ![(3013688114173/6218750000000 : ℚ), (7790271053793/32045898437500 : ℚ), (35129916082417/16787109375000 : ℚ)]
            pairLower := ![(79/320 : ℚ), (35/256 : ℚ), (331/416 : ℚ)]
            pairUpper := ![(333/704 : ℚ), (43/127 : ℚ), (947/1024 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1154805945759/10000000000000 : ℚ),(7217537161/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2568785824593/10000000000000 : ℚ),(1284392912297/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(45784471003/2000000000000 : ℚ),(28615294377/1250000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(5394902378879/10000000000000 : ℚ),(8429534967/15625000000 : ℚ)⟩]
            upperPowers := ![⟨(1324808941987/10000000000000 : ℚ),(331202235497/2500000000000 : ℚ)⟩, ⟨(537149014759/10000000000000 : ℚ),(13428725369/250000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-15533742537737/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (54298725078103/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-376777293497083/3980000000000000 : ℚ), (-899572522062617/32815000000000000 : ℚ), (-988453844644787/859500000000000 : ℚ)]
            pairSlope := ![(5844727899747/12437500000000 : ℚ), (1852649553901/8011474609375 : ℚ), (35516231712377/16787109375000 : ℚ)]
            pairLower := ![(79/320 : ℚ), (35/256 : ℚ), (331/416 : ℚ)]
            pairUpper := ![(333/704 : ℚ), (43/127 : ℚ), (947/1024 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138694129801/1250000000000 : ℚ),(1109553038409/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1234061933593/5000000000000 : ℚ),(2468123867187/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(106728907767/5000000000000 : ℚ),(42691563107/2000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(5333598545211/10000000000000 : ℚ),(1333399636303/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1246226187/9765625000 : ℚ),(1276135615489/10000000000000 : ℚ)⟩, ⟨(508836222937/10000000000000 : ℚ),(254418111469/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-50535245136601/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (162604710797697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-559926915077723/3947500000000000 : ℚ), (-234574989300937/8203750000000000 : ℚ), (-19538951053627/13281250000000 : ℚ)]
            pairSlope := ![(14884514802553/24671875000000 : ℚ), (7790271053793/32045898437500 : ℚ), (32820201053627/13281250000000 : ℚ)]
            pairLower := ![(191/640 : ℚ), (35/256 : ℚ), (747/832 : ℚ)]
            pairUpper := ![(23/44 : ℚ), (43/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148633073931/1000000000000 : ℚ),(1486330739311/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(602239669621/2000000000000 : ℚ),(1505599174053/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23877242993/625000000000 : ℚ),(382035887889/10000000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(186884228743/250000000000 : ℚ),(7475369149721/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1735173597211/10000000000000 : ℚ),(433793399303/2500000000000 : ℚ)⟩, ⟨(537149014759/10000000000000 : ℚ),(13428725369/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-803474857893/3200000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (63948571734509/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1102920928083511/7895000000000000 : ℚ), (-899572522062617/32815000000000000 : ℚ), (-2507647851877/1660156250000 : ℚ)]
            pairSlope := ![(14521914931161/24671875000000 : ℚ), (1852649553901/8011474609375 : ℚ), (4167804101877/1660156250000 : ℚ)]
            pairLower := ![(191/640 : ℚ), (35/256 : ℚ), (747/832 : ℚ)]
            pairUpper := ![(23/44 : ℚ), (43/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28695530639/200000000000 : ℚ),(1434776531951/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2906753260659/10000000000000 : ℚ),(145337663033/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7192449597/200000000000 : ℚ),(359622479851/10000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(7435197475767/10000000000000 : ℚ),(929399684471/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1679796564501/10000000000000 : ℚ),(839898282251/5000000000000 : ℚ)⟩, ⟨(508836222937/10000000000000 : ℚ),(254418111469/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1011RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10111Data) reserveBounds (by decide +kernel)

private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell10110Proof cell10111Proof

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-1/16 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (3/4 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-9326028492263/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (56111182966953/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(807878910123163/154915000000000000 : ℚ), (-13152082192969/2573500000000000 : ℚ), (-7982312968451/11000000000000 : ℚ)]
          pairSlope := ![(28495052316861/484109375000000 : ℚ), (103549224944989/804218750000000 : ℚ), (2090424347879/1289062500000 : ℚ)]
          pairLower := ![(-23/312 : ℚ), (3/73 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(601/2624 : ℚ), (83/304 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274294955653/10000000000000 : ℚ),(137147477827/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039095980869/10000000000000 : ℚ),(103909598087/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8758863401/10000000000000 : ℚ),(4379431701/5000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(186964318791/10000000000000 : ℚ),(23370539849/1250000000000 : ℚ)⟩, ⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-3592724903639/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (21387324243813/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(93153737371231/19364375000000000 : ℚ), (-123718833817917/25735000000000000 : ℚ), (-80942947287731/110000000000000 : ℚ)]
          pairSlope := ![(265423686477183/4841093750000000 : ℚ), (77675590900003/643375000000000 : ℚ), (1398916022857/859375000000 : ℚ)]
          pairLower := ![(-23/312 : ℚ), (3/73 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(601/2624 : ℚ), (83/304 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(256623207401/10000000000000 : ℚ),(128311603701/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(972151101991/10000000000000 : ℚ),(121518887749/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1537646171/2000000000000 : ℚ),(961028857/1250000000000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(21710222609/1250000000000 : ℚ),(173681780873/10000000000000 : ℚ)⟩, ⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-6321241415739/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (43924672370529/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(79267516248977/15430000000000000 : ℚ), (-497117021089/415000000000000 : ℚ), (-2600348965213609/3530000000000000 : ℚ)]
          pairSlope := ![(55629116809/1506835937500 : ℚ), (19022161728687/207500000000000 : ℚ), (45071530429167/27578125000000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (1/76 : ℚ), (217/352 : ℚ)]
          pairUpper := ![(1045/5312 : ℚ), (37/156 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185918865167/10000000000000 : ℚ),(11619929073/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(813419858713/10000000000000 : ℚ),(406709929357/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(1354397346789/5000000000000 : ℚ),(2708794693579/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(61999360419/5000000000000 : ℚ),(123998720839/10000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-2417697324823/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (16622176376619/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(141583528631/30136718750000 : ℚ), (-3704536377823/3320000000000000 : ℚ), (-2637441885675581/3530000000000000 : ℚ)]
          pairSlope := ![(1031543846379/30136718750000 : ℚ), (70810472885373/830000000000000 : ℚ), (45252028561399/27578125000000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (1/76 : ℚ), (217/352 : ℚ)]
          pairUpper := ![(1045/5312 : ℚ), (37/156 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172692666057/10000000000000 : ℚ),(86346333029/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47222091979/625000000000 : ℚ),(151110694333/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(1322031940363/5000000000000 : ℚ),(2644063880727/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(114316815063/10000000000000 : ℚ),(14289601883/1250000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-5531664327889/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (40385332297269/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(55528541829479/19290000000000000 : ℚ), (21632893141771/11430000000000000 : ℚ), (-790241862387407/1578750000000000 : ℚ)]
            pairSlope := ![(131260324622999/2335898437500000 : ℚ), (17675972143879/285750000000000 : ℚ), (1266364111067/986718750000 : ℚ)]
            pairLower := ![(-31/664 : ℚ), (-1/34 : ℚ), (17/32 : ℚ)]
            pairUpper := ![(589/2816 : ℚ), (59/280 : ℚ), (4255/5632 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81348004821/5000000000000 : ℚ),(162696009643/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(747876524023/10000000000000 : ℚ),(93484565503/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1275829863/5000000000000 : ℚ),(2551659727/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(146319813749/10000000000000 : ℚ),(117055851/8000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(293170114557/625000000000 : ℚ),(4690721832913/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-422097016773/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (15245087862939/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3192573561439/1205625000000000 : ℚ), (2493581112527/1428750000000000 : ℚ), (-6366669174468007/12630000000000000 : ℚ)]
            pairSlope := ![(15192319789097/291987304687500 : ℚ), (3271891259903/57150000000000 : ℚ), (6312308952763/4933593750000 : ℚ)]
            pairLower := ![(-31/664 : ℚ), (-1/34 : ℚ), (17/32 : ℚ)]
            pairUpper := ![(589/2816 : ℚ), (59/280 : ℚ), (4255/5632 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(942180841/62500000000 : ℚ),(150748934561/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86619817403/1250000000000 : ℚ),(27718341569/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2189184879/10000000000000 : ℚ),(27364811/125000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(135309183031/10000000000000 : ℚ),(16913647879/1250000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(925084748447/2000000000000 : ℚ),(1156355935559/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-9205885620309/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (55654960335453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-131994135916433/303090000000000000 : ℚ), (21632893141771/11430000000000000 : ℚ), (-265081417925857/354000000000000 : ℚ)]
            pairSlope := ![(62299894633031/591972656250000 : ℚ), (17675972143879/285750000000000 : ℚ), (2823749586317/1728515625000 : ℚ)]
            pairLower := ![(11/2656 : ℚ), (-1/34 : ℚ), (83/128 : ℚ)]
            pairUpper := ![(371/1408 : ℚ), (59/280 : ℚ), (2357/2816 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67690335443/2500000000000 : ℚ),(270761341773/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030647413619/10000000000000 : ℚ),(51532370681/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(368421/1000000000000 : ℚ),(3684211/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(1552436823969/5000000000000 : ℚ),(3104873647939/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(136474776679/5000000000000 : ℚ),(272949553359/10000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(3092663871051/5000000000000 : ℚ),(6185327742103/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-3545590052617/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (21208337481177/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-30874731843113/75772500000000000 : ℚ), (2493581112527/1428750000000000 : ℚ), (-672165217038097/885000000000000 : ℚ)]
            pairSlope := ![(233123988818633/2367890625000000 : ℚ), (3271891259903/57150000000000 : ℚ), (5669029550173/3457031250000 : ℚ)]
            pairLower := ![(11/2656 : ℚ), (-1/34 : ℚ), (83/128 : ℚ)]
            pairUpper := ![(371/1408 : ℚ), (59/280 : ℚ), (2357/2816 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31657054041/1250000000000 : ℚ),(253256432329/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(964015340053/10000000000000 : ℚ),(482007670027/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2800287/10000000000000 : ℚ),(87509/312500000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(607669352069/2000000000000 : ℚ),(1519173380173/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(31917654091/1250000000000 : ℚ),(255341232729/10000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(6130544696803/10000000000000 : ℚ),(1532636174201/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-151349057509/8000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (31796184775401/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(20454274806089/6170000000000000 : ℚ), (2067128693953/992500000000000 : ℚ), (-3968506370114077/7585000000000000 : ℚ)]
            pairSlope := ![(6777456763077/192812500000000 : ℚ), (11285107775529/248125000000000 : ℚ), (1247790789729/948125000000 : ℚ)]
            pairLower := ![(-1/14 : ℚ), (-1/24 : ℚ), (6/11 : ℚ)]
            pairUpper := ![(63/352 : ℚ), (27/146 : ℚ), (487/640 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6955379481/625000000000 : ℚ),(111286071697/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588818236581/10000000000000 : ℚ),(294409118291/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96062590089/10000000000000 : ℚ),(9606259009/1000000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(597795000389/1250000000000 : ℚ),(4782360003113/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-1433480620947/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (11918645733467/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1862215009229/617000000000000 : ℚ), (1511849339811/794000000000000 : ℚ), (-97550421621739/185000000000000 : ℚ)]
            pairSlope := ![(6244311884503/192812500000000 : ℚ), (519270681/12406250000 : ℚ), (759029695017/578125000000 : ℚ)]
            pairLower := ![(-1/14 : ℚ), (-1/24 : ℚ), (6/11 : ℚ)]
            pairUpper := ![(63/352 : ℚ), (27/146 : ℚ), (487/640 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102391472923/10000000000000 : ℚ),(25597868231/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67719578031/1250000000000 : ℚ),(541756624249/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(22036072629/2500000000000 : ℚ),(88144290517/10000000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(1179369042093/2500000000000 : ℚ),(4717476168373/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-6361794644997/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (44101887990381/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1550389007283/782500000000000 : ℚ), (2067128693953/992500000000000 : ℚ), (-68300981539057/88750000000000 : ℚ)]
            pairSlope := ![(2810904197409/39125000000000 : ℚ), (11285107775529/248125000000000 : ℚ), (3682960195101/2218750000000 : ℚ)]
            pairLower := ![(-3/112 : ℚ), (-1/24 : ℚ), (29/44 : ℚ)]
            pairUpper := ![(5/22 : ℚ), (27/146 : ℚ), (269/320 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46777901801/2500000000000 : ℚ),(37422321441/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(816701629451/10000000000000 : ℚ),(204175407363/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(284648389/5000000000000 : ℚ),(569296779/10000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(183095543363/10000000000000 : ℚ),(45773885841/2500000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-2433495963567/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (16691215650307/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(143593464563/78250000000000 : ℚ), (1511849339811/794000000000000 : ℚ), (-4990240440613207/6390000000000000 : ℚ)]
            pairSlope := ![(407972380739/6113281250000 : ℚ), (519270681/12406250000 : ℚ), (33287938009469/19968750000000 : ℚ)]
            pairLower := ![(-3/112 : ℚ), (-1/24 : ℚ), (29/44 : ℚ)]
            pairUpper := ![(5/22 : ℚ), (27/146 : ℚ), (269/320 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173821140253/10000000000000 : ℚ),(86910570127/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189672905117/2500000000000 : ℚ),(758691620469/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(95008811/2000000000000 : ℚ),(59380507/1250000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(170022007479/10000000000000 : ℚ),(4250550187/250000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-18237667695693/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (85593987524943/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11891666654589/5318000000000000 : ℚ), (-13152082192969/2573500000000000 : ℚ), (-2485353907519/1953125000000 : ℚ)]
          pairSlope := ![(51777174663461/332375000000000 : ℚ), (103549224944989/804218750000000 : ℚ), (4438478907519/1953125000000 : ℚ)]
          pairLower := ![(3/208 : ℚ), (3/73 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(107/328 : ℚ), (83/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67050248881/1250000000000 : ℚ),(536401991049/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(792536921527/5000000000000 : ℚ),(317014768611/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(107017889/10000000000000 : ℚ),(10701789/1000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-7113616706949/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (33032711489349/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-562603075853/265900000000000 : ℚ), (-123718833817917/25735000000000000 : ℚ), (-318181638361/244140625000 : ℚ)]
          pairSlope := ![(48958450150701/332375000000000 : ℚ), (77675590900003/643375000000000 : ℚ), (562322263361/244140625000 : ℚ)]
          pairLower := ![(3/208 : ℚ), (3/73 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(107/328 : ℚ), (83/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254057739533/5000000000000 : ℚ),(508115479067/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1501486885879/10000000000000 : ℚ),(37537172147/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10822293/1250000000000 : ℚ),(17315669/2000000000000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-2165274792193/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (61636900332987/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(7104254845993/5430000000000000 : ℚ), (-497117021089/415000000000000 : ℚ), (-513731083113563/441250000000000 : ℚ)]
            pairSlope := ![(1758031295767/21210937500000 : ℚ), (19022161728687/207500000000000 : ℚ), (29464851830667/13789062500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (1/76 : ℚ), (569/704 : ℚ)]
            pairUpper := ![(2549/10624 : ℚ), (37/156 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79605690889/2500000000000 : ℚ),(318422763557/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14267801003/125000000000 : ℚ),(1141424080241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(1125607388751/2000000000000 : ℚ),(1407009235939/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(52985958741/2500000000000 : ℚ),(42388766993/2000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-4182250066523/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (23558496215133/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(11011400803231/9050000000000000 : ℚ), (-3704536377823/3320000000000000 : ℚ), (-2100836365892119/1765000000000000 : ℚ)]
            pairSlope := ![(5456877491933/70703125000000 : ℚ), (70810472885373/830000000000000 : ℚ), (29806973313821/13789062500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (1/76 : ℚ), (569/704 : ℚ)]
            pairUpper := ![(2549/10624 : ℚ), (37/156 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(298732147607/10000000000000 : ℚ),(37341518451/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1070840737051/10000000000000 : ℚ),(267710184263/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(1113688962793/2000000000000 : ℚ),(2784222406983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39468886357/2000000000000 : ℚ),(98672215893/5000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-14717999043159/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (74784538098801/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8132828297593/2759000000000000 : ℚ), (-497117021089/415000000000000 : ℚ), (-1957649054243/1318359375000 : ℚ)]
            pairSlope := ![(13737255037471/107773437500000 : ℚ), (19022161728687/207500000000000 : ℚ), (3276008429243/1318359375000 : ℚ)]
            pairLower := ![(3/128 : ℚ), (1/76 : ℚ), (1273/1408 : ℚ)]
            pairUpper := ![(47/166 : ℚ), (37/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(432882324797/10000000000000 : ℚ),(216441162399/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1384898853681/10000000000000 : ℚ),(692449426841/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(396972543/10000000000000 : ℚ),(775337/19531250000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(1523489683019/2000000000000 : ℚ),(952181051887/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(331415166217/10000000000000 : ℚ),(165707583109/5000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-1143603496537/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (28746721828473/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-38243474394887/13795000000000000 : ℚ), (-3704536377823/3320000000000000 : ℚ), (-893467559231/585937500000 : ℚ)]
            pairSlope := ![(12899130914969/107773437500000 : ℚ), (70810472885373/830000000000000 : ℚ), (1479405059231/585937500000 : ℚ)]
            pairLower := ![(3/128 : ℚ), (1/76 : ℚ), (1273/1408 : ℚ)]
            pairUpper := ![(47/166 : ℚ), (37/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40842982019/1000000000000 : ℚ),(408429820191/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1306669174021/10000000000000 : ℚ),(653334587011/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(329045559/10000000000000 : ℚ),(8226139/250000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(7579155357621/10000000000000 : ℚ),(3789577678811/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(62230295449/2000000000000 : ℚ),(155575738623/5000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-2825683913449/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (72884071233063/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-368204859186323/40958000000000000 : ℚ), (21632893141771/11430000000000000 : ℚ), (-108613694338127/102500000000000 : ℚ)]
            pairSlope := ![(68298804679479/399980468750000 : ℚ), (17675972143879/285750000000000 : ℚ), (11318033463209/5605468750000 : ℚ)]
            pairLower := ![(73/1328 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(895/2816 : ℚ), (59/280 : ℚ), (5173/5632 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51942718997/1250000000000 : ℚ),(415541751977/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674852511417/5000000000000 : ℚ),(269941004567/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1982927903/5000000000000 : ℚ),(3965855807/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(56600993213/1250000000000 : ℚ),(90561589141/2000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(1987263957003/2500000000000 : ℚ),(7949055828013/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-5484808794749/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (27994991181531/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5238799632772823/614370000000000000 : ℚ), (2493581112527/1428750000000000 : ℚ), (-1330257273383807/1230000000000000 : ℚ)]
            pairSlope := ![(193627073683769/1199941406250000 : ℚ), (3271891259903/57150000000000 : ℚ), (17146335686777/8408203125000 : ℚ)]
            pairLower := ![(73/1328 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(895/2816 : ℚ), (59/280 : ℚ), (5173/5632 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195886028383/5000000000000 : ℚ),(391772056767/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31812489979/250000000000 : ℚ),(1272499599161/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(857596831/2500000000000 : ℚ),(137215493/400000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8551721599/200000000000 : ℚ),(427586079951/10000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(989417418499/1250000000000 : ℚ),(7915339347993/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-20446082220613/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (91981096095519/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-75624542687647/3112800000000000 : ℚ), (21632893141771/11430000000000000 : ℚ), (-1685713310669/1171875000000 : ℚ)]
            pairSlope := ![(611839059644923/2431875000000000 : ℚ), (17675972143879/285750000000000 : ℚ), (2857588310669/1171875000000 : ℚ)]
            pairLower := ![(281/2656 : ℚ), (-1/34 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(131/352 : ℚ), (59/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150338839857/2500000000000 : ℚ),(601355359429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(851676815699/5000000000000 : ℚ),(1703353631399/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11616125011/5000000000000 : ℚ),(23232250023/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(693373607793/10000000000000 : ℚ),(346686803897/5000000000000 : ℚ)⟩, ⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-7991909177669/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (35572863001951/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1814102049391391/77820000000000000 : ℚ), (2493581112527/1428750000000000 : ℚ), (-346017455587/234375000000 : ℚ)]
            pairSlope := ![(583566515688827/2431875000000000 : ℚ), (3271891259903/57150000000000 : ℚ), (580392455587/234375000000 : ℚ)]
            pairLower := ![(281/2656 : ℚ), (-1/34 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(131/352 : ℚ), (59/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(285425327773/5000000000000 : ℚ),(570850655547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161694831827/1000000000000 : ℚ),(1616948318271/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10382099569/5000000000000 : ℚ),(20764199139/10000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(659938915117/10000000000000 : ℚ),(329969457559/5000000000000 : ℚ)⟩, ⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-9834266404183/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (58017549979827/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13424766337117/6350000000000000 : ℚ), (2067128693953/992500000000000 : ℚ), (-5587614006769447/5195000000000000 : ℚ)]
            pairSlope := ![(23705032922571/198437500000000 : ℚ), (11285107775529/248125000000000 : ℚ), (16535093675749/8117187500000 : ℚ)]
            pairLower := ![(1/56 : ℚ), (-1/24 : ℚ), (17/22 : ℚ)]
            pairUpper := ![(97/352 : ℚ), (27/146 : ℚ), (589/640 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(289243129533/10000000000000 : ℚ),(144621564767/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10743990737/100000000000 : ℚ),(1074399073701/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(7991445944651/10000000000000 : ℚ),(1997861486163/2500000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-3792241257921/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (22135695774797/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3150597709479/1587500000000000 : ℚ), (1511849339811/794000000000000 : ℚ), (-2281759009730179/2078000000000000 : ℚ)]
            pairSlope := ![(22227283023253/198437500000000 : ℚ), (519270681/12406250000 : ℚ), (6681665028533/3246875000000 : ℚ)]
            pairLower := ![(1/56 : ℚ), (-1/24 : ℚ), (17/22 : ℚ)]
            pairUpper := ![(97/352 : ℚ), (27/146 : ℚ), (589/640 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67718593891/2500000000000 : ℚ),(54174875113/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1006167989763/10000000000000 : ℚ),(251541997441/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(7958333455609/10000000000000 : ℚ),(795833345561/1000000000000 : ℚ)⟩] }
        )
        (.split 0 (23/32 : ℚ)
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-15714658739139/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (77934305957481/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1057795678241589/70495000000000000 : ℚ), (4064164132109/2255000000000000 : ℚ), (-18077254160101/12500000000000 : ℚ)]
              pairSlope := ![(426126980473403/2202968750000000 : ℚ), (52990357757239/1127500000000000 : ℚ), (30577254160101/12500000000000 : ℚ)]
              pairLower := ![(449/5344 : ℚ), (-1/28 : ℚ), (39/44 : ℚ)]
              pairUpper := ![(57/176 : ℚ), (27/146 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462195845267/10000000000000 : ℚ),(115548961317/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1443227888101/10000000000000 : ℚ),(721613944051/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2493766019/2000000000000 : ℚ),(779301881/625000000000 : ℚ)⟩, ⟨(123786509/1000000000000 : ℚ),(1237865091/10000000000000 : ℚ)⟩, ⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-6112637327367/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (29993845454089/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1007134345209677/70495000000000000 : ℚ), (1487318342391/902000000000000 : ℚ), (-2319355343663/1562500000000 : ℚ)]
              pairSlope := ![(806952444498453/4405937500000000 : ℚ), (9749591080089/225500000000000 : ℚ), (3881855343663/1562500000000 : ℚ)]
              pairLower := ![(449/5344 : ℚ), (-1/28 : ℚ), (39/44 : ℚ)]
              pairUpper := ![(57/176 : ℚ), (27/146 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(436616951953/10000000000000 : ℚ),(218308475977/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1363356611549/10000000000000 : ℚ),(27267132231/200000000000 : ℚ)⟩]
              lowerPowers := ![⟨(5508263481/5000000000000 : ℚ),(11016526963/10000000000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩, ⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-12983769771367/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (69108229044549/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-15821232535747/1670000000000000 : ℚ), (14182018940301/7670000000000000 : ℚ), (-1133272972579/781250000000 : ℚ)]
              pairSlope := ![(4189478819119/26093750000000 : ℚ), (7645484829429/191750000000000 : ℚ), (1914522972579/781250000000 : ℚ)]
              pairLower := ![(1/16 : ℚ), (-1/24 : ℚ), (199/224 : ℚ)]
              pairUpper := ![(211/704 : ℚ), (103/596 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(381875581509/10000000000000 : ℚ),(38187558151/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1279782019343/10000000000000 : ℚ),(79986376209/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(7264967182029/10000000000000 : ℚ),(726496718203/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(77294117903/2000000000000 : ℚ),(96617647379/2500000000000 : ℚ)⟩, ⟨(21849203723/2500000000000 : ℚ),(87396814893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-5032562983067/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (26503179575697/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-2996043255229/334000000000000 : ℚ), (12917310717429/7670000000000000 : ℚ), (-11632752021251/7812500000000 : ℚ)]
              pairSlope := ![(3948911490953/26093750000000 : ℚ), (1095868616421/29960937500000 : ℚ), (19445252021251/7812500000000 : ℚ)]
              pairLower := ![(1/16 : ℚ), (-1/24 : ℚ), (199/224 : ℚ)]
              pairUpper := ![(211/704 : ℚ), (103/596 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(359468784503/10000000000000 : ℚ),(44933598063/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1204689980713/10000000000000 : ℚ),(602344990357/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(3611053427053/5000000000000 : ℚ),(7222106854107/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(363874766223/10000000000000 : ℚ),(22742172889/625000000000 : ℚ)⟩, ⟨(8005254689/1000000000000 : ℚ),(80052546891/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-25534404899329/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (105795619466391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-243975245040713/12920000000000000 : ℚ), (-159611292102013/3001250000000000 : ℚ), (-4243759187667/5000000000000 : ℚ)]
          pairSlope := ![(93693789100587/403750000000000 : ℚ), (1033385663207439/3001250000000000 : ℚ), (3950468957279/2226562500000 : ℚ)]
          pairLower := ![(109/1248 : ℚ), (27/146 : ℚ), (171/256 : ℚ)]
          pairUpper := ![(479/1312 : ℚ), (61/152 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375505954401/5000000000000 : ℚ),(751011908803/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979589069133/5000000000000 : ℚ),(1959178138267/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13844337051/10000000000000 : ℚ),(3461084263/2500000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(329195989697/5000000000000 : ℚ),(131678395879/2000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-10021979365591/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (41084239448087/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-25688431713321/1421200000000000 : ℚ), (-1236873653321049/24010000000000000 : ℚ), (-8629555254019/10000000000000 : ℚ)]
          pairSlope := ![(245361793904019/1110312500000000 : ℚ), (992555482403459/3001250000000000 : ℚ), (1325139448097/742187500000 : ℚ)]
          pairLower := ![(109/1248 : ℚ), (27/146 : ℚ), (171/256 : ℚ)]
          pairUpper := ![(479/1312 : ℚ), (61/152 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(715855668969/10000000000000 : ℚ),(71585566897/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(933732714729/5000000000000 : ℚ),(1867465429459/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12255548687/10000000000000 : ℚ),(765971793/625000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(626043651011/10000000000000 : ℚ),(156510912753/2500000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-20543193452583/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (92255924596779/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26656962657393/2035000000000000 : ℚ), (-1002375760457439/24970000000000000 : ℚ), (-654820409846021/762500000000000 : ℚ)]
          pairSlope := ![(6272379412319/31796875000000 : ℚ), (91756192351863/312125000000000 : ℚ), (42545268971821/23828125000000 : ℚ)]
          pairLower := ![(9/128 : ℚ), (49/304 : ℚ), (949/1408 : ℚ)]
          pairUpper := ![(899/2656 : ℚ), (29/78 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604211572133/10000000000000 : ℚ),(302105786067/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213555381011/1250000000000 : ℚ),(1708443048089/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(344660572907/1000000000000 : ℚ),(3446605729071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(107340934641/2000000000000 : ℚ),(268352336603/5000000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-8030572386897/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (35682281361639/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-355505414547693/28490000000000000 : ℚ), (-38657062172911/998800000000000 : ℚ), (-532723414201453/610000000000000 : ℚ)]
          pairSlope := ![(20818763663293/111289062500000 : ℚ), (438726947751651/1560625000000000 : ℚ), (8564233506257/4765625000000 : ℚ)]
          pairLower := ![(9/128 : ℚ), (49/304 : ℚ), (949/1408 : ℚ)]
          pairUpper := ![(899/2656 : ℚ), (29/78 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143403078337/2500000000000 : ℚ),(573612313349/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(810960940037/5000000000000 : ℚ),(64876875203/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(3379284711209/10000000000000 : ℚ),(337928471121/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(50840751081/1000000000000 : ℚ),(508407510811/10000000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-38359819776103/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (136695820933359/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1275959886327427/24122500000000000 : ℚ), (-159611292102013/3001250000000000 : ℚ), (-2214557799697/1660156250000 : ℚ)]
          pairSlope := ![(55997603659569/150765625000000 : ℚ), (1033385663207439/3001250000000000 : ℚ), (3874714049697/1660156250000 : ℚ)]
          pairLower := ![(135/832 : ℚ), (27/146 : ℚ), (427/512 : ℚ)]
          pairUpper := ![(73/164 : ℚ), (61/152 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1128229993413/10000000000000 : ℚ),(564114996707/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1265702045679/5000000000000 : ℚ),(2531404091359/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(73717091857/10000000000000 : ℚ),(36858545929/5000000000000 : ℚ)⟩, ⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(3062642975151/5000000000000 : ℚ),(6125285950303/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-15169717211009/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (53485488496561/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-990860334235219/19298000000000000 : ℚ), (-1236873653321049/24010000000000000 : ℚ), (-2269905630647/1660156250000 : ℚ)]
          pairSlope := ![(16863210461617/47114257812500 : ℚ), (992555482403459/3001250000000000 : ℚ), (3930061880647/1660156250000 : ℚ)]
          pairLower := ![(135/832 : ℚ), (27/146 : ℚ), (427/512 : ℚ)]
          pairUpper := ![(73/164 : ℚ), (61/152 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270887807339/2500000000000 : ℚ),(1083551229357/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97246342721/400000000000 : ℚ),(1215579284013/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4206866529/625000000000 : ℚ),(13461972893/2000000000000 : ℚ)⟩, ⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(758742264919/1250000000000 : ℚ),(6069938119353/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-30613398053321/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (118596960442449/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1102929398696399/28995000000000000 : ℚ), (-1002375760457439/24970000000000000 : ℚ), (-8010569112289/5976562500000 : ℚ)]
          pairSlope := ![(35358105611773/113261718750000 : ℚ), (91756192351863/312125000000000 : ℚ), (13987131612289/5976562500000 : ℚ)]
          pairLower := ![(35/256 : ℚ), (49/304 : ℚ), (2357/2816 : ℚ)]
          pairUpper := ![(34/83 : ℚ), (29/78 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90039406039/1000000000000 : ℚ),(900394060391/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2196240008193/10000000000000 : ℚ),(1098120004097/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(3092663871051/5000000000000 : ℚ),(6185327742103/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(898425823949/10000000000000 : ℚ),(17968516479/200000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-12055862837323/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (46210441798301/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-133138747169207/3624375000000000 : ℚ), (-38657062172911/998800000000000 : ℚ), (-6158580208789/4482421875000 : ℚ)]
          pairSlope := ![(33913340994977/113261718750000 : ℚ), (438726947751651/1560625000000000 : ℚ), (10641002083789/4482421875000 : ℚ)]
          pairLower := ![(35/256 : ℚ), (49/304 : ℚ), (2357/2816 : ℚ)]
          pairUpper := ![(34/83 : ℚ), (29/78 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(861133059807/10000000000000 : ℚ),(26910408119/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420094925439/2000000000000 : ℚ),(525118656799/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(6130544696803/10000000000000 : ℚ),(1532636174201/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(859215826159/10000000000000 : ℚ),(10740197827/125000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 3 (3/4 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-19127012953061/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (88198794346491/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6439216873628653/278610000000000000 : ℚ), (-2427084232367/90000000000000 : ℚ), (-3529329467702473/5550000000000000 : ℚ)]
          pairSlope := ![(126834531584563/544160156250000 : ℚ), (551020728691/2250000000000 : ℚ), (16027642544771/10839843750000 : ℚ)]
          pairLower := ![(293/2656 : ℚ), (1/8 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(491/1408 : ℚ), (7/20 : ℚ), (2249/2816 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1125118409/20000000000 : ℚ),(562559204501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102081937901/625000000000 : ℚ),(1633311006417/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13004593707/5000000000000 : ℚ),(5201837483/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(290845845809/5000000000000 : ℚ),(581691691619/10000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(544958427873/1000000000000 : ℚ),(5449584278731/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-1493417491291/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (34067992016267/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-256877007450129/11608750000000000 : ℚ), (-2327264133281/90000000000000 : ℚ), (-3569208902835769/5550000000000000 : ℚ)]
          pairSlope := ![(160855328237131/725546875000000 : ℚ), (262289177927/1125000000000 : ℚ), (16042485525803/10839843750000 : ℚ)]
          pairLower := ![(293/2656 : ℚ), (1/8 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(491/1408 : ℚ), (7/20 : ℚ), (2249/2816 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106672677949/2000000000000 : ℚ),(266681694873/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24196017057/156250000000 : ℚ),(1548545091649/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4658957591/2000000000000 : ℚ),(5823696989/2500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(137961151729/2500000000000 : ℚ),(551844606917/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(2694332675173/5000000000000 : ℚ),(5388665350347/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-25344285920787/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (21059793303903/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-45072564830359/1095351562500000 : ℚ), (-2427084232367/90000000000000 : ℚ), (-4030617810332453/4635000000000000 : ℚ)]
          pairSlope := ![(84721730937173/273837890625000 : ℚ), (551020728691/2250000000000 : ℚ), (2022277041851/1131591796875 : ℚ)]
          pairLower := ![(1631/10624 : ℚ), (1/8 : ℚ), (359/512 : ℚ)]
          pairUpper := ![(277/704 : ℚ), (7/20 : ℚ), (1219/1408 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745420174139/10000000000000 : ℚ),(37271008707/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60936901921/312500000000 : ℚ),(1949980861473/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(63481609223/10000000000000 : ℚ),(7935201153/1250000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3834653406393/10000000000000 : ℚ),(1917326703197/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(805840697391/10000000000000 : ℚ),(50365043587/625000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(6776147285449/10000000000000 : ℚ),(135522945709/200000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-397839324709/3200000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (40885712401787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3713620943818919/93470000000000000 : ℚ), (-2327264133281/90000000000000 : ℚ), (-2732678956614341/3090000000000000 : ℚ)]
          pairSlope := ![(108238739084487/365117187500000 : ℚ), (262289177927/1125000000000 : ℚ), (5427214727363/3017578125000 : ℚ)]
          pairLower := ![(1631/10624 : ℚ), (1/8 : ℚ), (359/512 : ℚ)]
          pairUpper := ![(277/704 : ℚ), (7/20 : ℚ), (1219/1408 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14208547311/200000000000 : ℚ),(710427365551/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232305184101/1250000000000 : ℚ),(1858441472809/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14450944429/2500000000000 : ℚ),(57803777717/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(235449275411/625000000000 : ℚ),(3767188406577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76912079251/1000000000000 : ℚ),(769120792511/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(3363743674387/5000000000000 : ℚ),(269099493951/400000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-15749292726463/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (78042408089679/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-46542224012643/2890000000000000 : ℚ), (-4150051133041/187625000000000 : ℚ), (-2193577391722197/3335000000000000 : ℚ)]
          pairSlope := ![(35551956596387/180625000000000 : ℚ), (102342635869533/469062500000000 : ℚ), (7857269835591/5210937500000 : ℚ)]
          pairLower := ![(5/56 : ℚ), (11/96 : ℚ), (27/44 : ℚ)]
          pairUpper := ![(57/176 : ℚ), (24/73 : ℚ), (257/320 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(463214491953/10000000000000 : ℚ),(231607245977/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(722614889719/5000000000000 : ℚ),(1445229779439/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(2675222674337/10000000000000 : ℚ),(1337611337169/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(5532411705461/10000000000000 : ℚ),(2766205852731/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-6126358902059/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (30036674235667/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-22168435832887/1445000000000000 : ℚ), (-3965825704511/187625000000000 : ℚ), (-887860394180127/1334000000000000 : ℚ)]
          pairSlope := ![(16834997728703/90312500000000 : ℚ), (1942243291989/9381250000000 : ℚ), (7868861387651/5210937500000 : ℚ)]
          pairLower := ![(5/56 : ℚ), (11/96 : ℚ), (27/44 : ℚ)]
          pairUpper := ![(57/176 : ℚ), (24/73 : ℚ), (257/320 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(437597064431/10000000000000 : ℚ),(27349816527/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(341325843587/2500000000000 : ℚ),(1365303374349/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(1305345557407/5000000000000 : ℚ),(522138222963/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(2736047627889/5000000000000 : ℚ),(5472095255779/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-20614490255409/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (92457391055733/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-339875224377471/11650000000000000 : ℚ), (-4150051133041/187625000000000 : ℚ), (-2479327732353629/2790000000000000 : ℚ)]
          pairSlope := ![(47208725807551/182031250000000 : ℚ), (102342635869533/469062500000000 : ℚ), (15782415683749/8718750000000 : ℚ)]
          pairLower := ![(57/448 : ℚ), (11/96 : ℚ), (125/176 : ℚ)]
          pairUpper := ![(4/11 : ℚ), (24/73 : ℚ), (139/160 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(303154268461/5000000000000 : ℚ),(606308536923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1712173908439/10000000000000 : ℚ),(42804347711/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38230631561/10000000000000 : ℚ),(19115315781/5000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(496229804231/1250000000000 : ℚ),(3969838433849/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-8058960169467/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (35762497945933/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-326443407577959/11650000000000000 : ℚ), (-3965825704511/187625000000000 : ℚ), (-2522358529661479/2790000000000000 : ℚ)]
          pairSlope := ![(22511721102717/91015625000000 : ℚ), (1942243291989/9381250000000 : ℚ), (31778168373919/17437500000000 : ℚ)]
          pairLower := ![(57/448 : ℚ), (11/96 : ℚ), (125/176 : ℚ)]
          pairUpper := ![(4/11 : ℚ), (24/73 : ℚ), (139/160 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(575640012103/10000000000000 : ℚ),(71955001513/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1625568088451/10000000000000 : ℚ),(406392022113/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17242940077/5000000000000 : ℚ),(6897176031/2000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(975624522737/2500000000000 : ℚ),(3902498090949/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-37210069081367/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (134101612745703/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14360384863454869/201665000000000000 : ℚ), (-96513506994731/2735000000000000 : ℚ), (-2372213814647/1826171875000 : ℚ)]
          pairSlope := ![(107135955642651/252081250000000 : ℚ), (73481663351049/273500000000000 : ℚ), (4198385689647/1826171875000 : ℚ)]
          pairLower := ![(1045/5312 : ℚ), (22/141 : ℚ), (837/1024 : ℚ)]
          pairUpper := ![(79/170 : ℚ), (7/20 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1094413796509/10000000000000 : ℚ),(109441379651/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1241681599497/5000000000000 : ℚ),(496672639799/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(61999360419/5000000000000 : ℚ),(123998720839/10000000000000 : ℚ)⟩, ⟨(66320781333/10000000000000 : ℚ),(33160390667/5000000000000 : ℚ)⟩, ⟨(362600894397/625000000000 : ℚ),(5801614310353/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1262935173453/10000000000000 : ℚ),(631467586727/5000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-14706748338531/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (10488176407159/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-83976648133766939/1209990000000000000 : ℚ), (-37123023011229/1094000000000000 : ℚ), (-1215207021151/913085937500 : ℚ)]
          pairSlope := ![(310742050928029/756243750000000 : ℚ), (7007529529731/27350000000000 : ℚ), (2128292958651/913085937500 : ℚ)]
          pairLower := ![(1045/5312 : ℚ), (22/141 : ℚ), (837/1024 : ℚ)]
          pairUpper := ![(79/170 : ℚ), (7/20 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1050482024179/10000000000000 : ℚ),(52524101209/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(595919114043/2500000000000 : ℚ),(2383676456173/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(114316815063/10000000000000 : ℚ),(14289601883/1250000000000 : ℚ)⟩, ⟨(15109490541/2500000000000 : ℚ),(12087592433/2000000000000 : ℚ)⟩, ⟨(5743414082697/10000000000000 : ℚ),(2871707041349/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(607729015129/5000000000000 : ℚ),(1215458030259/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-32179081627139/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (122380623889551/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13009746481795991/181190000000000000 : ℚ), (-12433372146773/525000000000000 : ℚ), (-8070785393724107/7090000000000000 : ℚ)]
            pairSlope := ![(580104902206731/1415546875000000 : ℚ), (14346818711453/65625000000000 : ℚ), (29176671235459/13847656250000 : ℚ)]
            pairLower := ![(775/3648 : ℚ), (1/8 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(617/1408 : ℚ), (43/134 : ℚ), (5219/5632 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(946443577267/10000000000000 : ℚ),(236610894317/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1133153924903/5000000000000 : ℚ),(2266307849807/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7630211233/500000000000 : ℚ),(152604224661/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1077811405213/10000000000000 : ℚ),(538905702607/5000000000000 : ℚ)⟩, ⟨(464709846349/10000000000000 : ℚ),(9294196927/200000000000 : ℚ)⟩, ⟨(1628270492291/2000000000000 : ℚ),(508834528841/625000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-12684155434269/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (47728784580191/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3166769522145989/45297500000000000 : ℚ), (-848772646133/37500000000000 : ℚ), (-8247690695009699/7090000000000000 : ℚ)]
            pairSlope := ![(139981297759743/353886718750000 : ℚ), (3887803327847/18750000000000 : ℚ), (29503292266833/13847656250000 : ℚ)]
            pairLower := ![(775/3648 : ℚ), (1/8 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(617/1408 : ℚ), (43/134 : ℚ), (5219/5632 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(453005551223/5000000000000 : ℚ),(906011102447/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216949020819/1000000000000 : ℚ),(2169490208191/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5649225251/400000000000 : ℚ),(35307657819/2500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1034253264511/10000000000000 : ℚ),(8080103629/78125000000 : ℚ)⟩, ⟨(439035923607/10000000000000 : ℚ),(54879490451/1250000000000 : ℚ)⟩, ⟨(8110409628861/10000000000000 : ℚ),(4055204814431/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-41073770999439/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (142707794442453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1783512126409713/16905312500000000 : ℚ), (-12433372146773/525000000000000 : ℚ), (-735490968211/498046875000 : ℚ)]
            pairSlope := ![(2149549917124797/4226328125000000 : ℚ), (14346818711453/65625000000000 : ℚ), (1233537843211/498046875000 : ℚ)]
            pairLower := ![(5653/21888 : ℚ), (1/8 : ℚ), (461/512 : ℚ)]
            pairUpper := ![(85/176 : ℚ), (43/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1208052088217/10000000000000 : ℚ),(604026044109/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2642736934119/10000000000000 : ℚ),(66068423353/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(129290569657/5000000000000 : ℚ),(51716227863/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(464709846349/10000000000000 : ℚ),(9294196927/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-16263547497523/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (55908546467653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-55926088988302407/540970000000000000 : ℚ), (-848772646133/37500000000000 : ℚ), (-503466216513/332031250000 : ℚ)]
            pairSlope := ![(2087181325698183/4226328125000000 : ℚ), (3887803327847/18750000000000 : ℚ), (835497466513/332031250000 : ℚ)]
            pairLower := ![(5653/21888 : ℚ), (1/8 : ℚ), (461/512 : ℚ)]
            pairUpper := ![(85/176 : ℚ), (43/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1161681964107/10000000000000 : ℚ),(290420491027/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2541297566711/10000000000000 : ℚ),(317662195839/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48331523549/2000000000000 : ℚ),(120828808873/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(439035923607/10000000000000 : ℚ),(54879490451/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-29796381301443/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (4663764919431/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5089610632373061/100250000000000000 : ℚ), (-71457306910931/2569375000000000 : ℚ), (-5126687990207/3917968750000 : ℚ)]
          pairSlope := ![(277401988182249/783203125000000 : ℚ), (1210173504614681/5138750000000000 : ℚ), (9044656740207/3917968750000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (41/296 : ℚ), (4629/5632 : ℚ)]
          pairUpper := ![(73/171 : ℚ), (24/73 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(876364155923/10000000000000 : ℚ),(219091038981/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1079575212831/5000000000000 : ℚ),(2159150425663/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(24043561433/5000000000000 : ℚ),(48087122867/10000000000000 : ℚ)⟩, ⟨(2944396195407/5000000000000 : ℚ),(1177758478163/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(502171693409/5000000000000 : ℚ),(1004343386819/10000000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-11728236831119/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (1816291948141/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2466872475662767/50125000000000000 : ℚ), (-13689116527721/513875000000000 : ℚ), (-26265548247041/19589843750000 : ℚ)]
          pairSlope := ![(266871982600881/783203125000000 : ℚ), (45995905142207/205550000000000 : ℚ), (45855391997041/19589843750000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (41/296 : ℚ), (4629/5632 : ℚ)]
          pairUpper := ![(73/171 : ℚ), (24/73 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(837731202221/10000000000000 : ℚ),(418865601111/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2063968122887/10000000000000 : ℚ),(257996015361/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(10890389411/2500000000000 : ℚ),(8712311529/2000000000000 : ℚ)⟩, ⟨(1457832000067/2500000000000 : ℚ),(5831328000269/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(962495176529/10000000000000 : ℚ),(96249517653/1000000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-25958571825447/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (106898772921867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-249465901689327/4865000000000000 : ℚ), (-169743487410871/8590000000000000 : ℚ), (-2203282227105979/1910000000000000 : ℚ)]
            pairSlope := ![(51811143811471/152031250000000 : ℚ), (5304439153017/26843750000000 : ℚ), (126776706507/59687500000 : ℚ)]
            pairLower := ![(491/2752 : ℚ), (11/96 : ℚ), (71/88 : ℚ)]
            pairUpper := ![(71/176 : ℚ), (43/141 : ℚ), (1189/1280 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(763487406629/10000000000000 : ℚ),(76348740663/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49490172649/250000000000 : ℚ),(1979606905961/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(952509397/100000000000 : ℚ),(95250939701/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(560137084713/1000000000000 : ℚ),(5601370847131/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(40501697521/1000000000000 : ℚ),(405016975211/10000000000000 : ℚ)⟩, ⟨(1638906150591/2000000000000 : ℚ),(2048632688239/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-10191569244161/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (41525300785067/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-422746430315589/8513750000000000 : ℚ), (-8087130930219/429500000000000 : ℚ), (-20269002429975031/17190000000000000 : ℚ)]
            pairSlope := ![(348304922009319/1064218750000000 : ℚ), (5016929487213/26843750000000 : ℚ), (14425380418823/6714843750000 : ℚ)]
            pairLower := ![(491/2752 : ℚ), (11/96 : ℚ), (71/88 : ℚ)]
            pairUpper := ![(71/176 : ℚ), (43/141 : ℚ), (1189/1280 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181992307931/2500000000000 : ℚ),(29118769269/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117969604503/625000000000 : ℚ),(1887513672049/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4369290559/500000000000 : ℚ),(87385811181/10000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(554157366259/1000000000000 : ℚ),(5541573662591/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(381667950699/10000000000000 : ℚ),(3816679507/100000000000 : ℚ)⟩, ⟨(1020546262797/1250000000000 : ℚ),(8164370102377/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-32812799018203/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (123892607890863/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-68550768706567/906600000000000 : ℚ), (-169743487410871/8590000000000000 : ℚ), (-15760669306051/10625000000000 : ℚ)]
            pairSlope := ![(447634654605391/1062421875000000 : ℚ), (5304439153017/26843750000000 : ℚ), (26385669306051/10625000000000 : ℚ)]
            pairLower := ![(1203/5504 : ℚ), (11/96 : ℚ), (159/176 : ℚ)]
            pairUpper := ![(39/88 : ℚ), (43/141 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(965082324063/10000000000000 : ℚ),(30158822627/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147153776767/5000000000000 : ℚ),(458861510707/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(82386385569/5000000000000 : ℚ),(164772771139/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(3800651395179/5000000000000 : ℚ),(7601302790359/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(222229249621/2000000000000 : ℚ),(555573124053/5000000000000 : ℚ)⟩, ⟨(40501697521/1000000000000 : ℚ),(405016975211/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-12938622243943/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (48335915877029/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1670006281974077/22665000000000000 : ℚ), (-8087130930219/429500000000000 : ℚ), (-647370759427/425000000000 : ℚ)]
            pairSlope := ![(432385131295337/1062421875000000 : ℚ), (5016929487213/26843750000000 : ℚ), (1072370759427/425000000000 : ℚ)]
            pairLower := ![(1203/5504 : ℚ), (11/96 : ℚ), (159/176 : ℚ)]
            pairUpper := ![(39/88 : ℚ), (43/141 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(924187303137/10000000000000 : ℚ),(462093651569/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2197087085319/10000000000000 : ℚ),(54927177133/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38177265171/2500000000000 : ℚ),(30541812137/2000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(3781396864287/5000000000000 : ℚ),(302511749143/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1066842530653/10000000000000 : ℚ),(533421265327/5000000000000 : ℚ)⟩, ⟨(381667950699/10000000000000 : ℚ),(3816679507/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11111Data) reserveBounds (by decide +kernel)

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell11110Proof cell11111Proof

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
      (∀ i, u i ∈ Set.Icc ((![1/2,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![3/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,1/2,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,1/2,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart034
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,0,-1,1/2] : Fin 4 → ℝ) i) ((![1/2,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![1/2,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![3/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart004.checkedPacket, HlawkaHalfFarEta12CoverPart034.checkedPacket⟩

#print axioms solution
