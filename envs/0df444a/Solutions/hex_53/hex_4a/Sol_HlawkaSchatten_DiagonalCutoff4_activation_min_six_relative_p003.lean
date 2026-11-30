-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p003
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T23:32:27.62402+00:00
-- url     : https://prove2.me/submissions/1753d25c-5c73-41de-9d9a-8ed498414f18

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
namespace HlawkaHalfMinSixRelativeFace0Part009
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-36448119268899/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (132366033982863/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1224802206294391/32415000000000000 : ℚ), (-1267995393726303/4045000000000000 : ℚ), (-508083242591477/1816250000000000 : ℚ)]
        pairSlope := ![(72369282822047/607781250000000 : ℚ), (3938929457070919/4045000000000000 : ℚ), (234028844521889/227031250000000 : ℚ)]
        pairLower := ![(-12/59 : ℚ), (35/83 : ℚ), (59/188 : ℚ)]
        pairUpper := ![(219/544 : ℚ), (79/118 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1072003507907/10000000000000 : ℚ),(268000876977/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1225611425767/5000000000000 : ℚ),(490244570307/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(135671595673/10000000000000 : ℚ),(67835797837/5000000000000 : ℚ)⟩, ⟨(194313451491/2000000000000 : ℚ),(60722953591/625000000000 : ℚ)⟩, ⟨(437596901703/10000000000000 : ℚ),(54699612713/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(857199839163/10000000000000 : ℚ),(214299959791/2500000000000 : ℚ)⟩, ⟨(846158527209/2500000000000 : ℚ),(3384634108837/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-14400080259653/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (51742349841171/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(773973432831911/21610000000000000 : ℚ), (-3799762662550169/12135000000000000 : ℚ), (-4065992816391669/14530000000000000 : ℚ)]
        pairSlope := ![(231956937226349/2025937500000000 : ℚ), (730539319621199/758437500000000 : ℚ), (58078171617183/56757812500000 : ℚ)]
        pairLower := ![(-12/59 : ℚ), (35/83 : ℚ), (59/188 : ℚ)]
        pairUpper := ![(219/544 : ℚ), (79/118 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514288580701/5000000000000 : ℚ),(1028577161403/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117596249639/500000000000 : ℚ),(2351924992781/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(62643411211/5000000000000 : ℚ),(125286822423/10000000000000 : ℚ)⟩, ⟨(186102566997/2000000000000 : ℚ),(465256417493/5000000000000 : ℚ)⟩, ⟨(206480456107/5000000000000 : ℚ),(82592182443/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(819076265771/10000000000000 : ℚ),(204769066443/2500000000000 : ℚ)⟩, ⟨(3317408712857/10000000000000 : ℚ),(1658704356429/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-68932071667101/200000000000000 : ℚ)]
        slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (39541593234267/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10710950868611/1320000000000000 : ℚ), (-2940937300753/6000000000000 : ℚ), (-5604922601042083/12070000000000000 : ℚ)]
        pairSlope := ![(634631406459517/1732500000000000 : ℚ), (1669245450917281/1320000000000000 : ℚ), (245078131013539/188593750000000 : ℚ)]
        pairLower := ![(21/944 : ℚ), (44/83 : ℚ), (1331/3008 : ℚ)]
        pairUpper := ![(147/272 : ℚ), (44/59 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25342673407/125000000000 : ℚ),(2027413872561/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1830629316401/5000000000000 : ℚ),(3661258632803/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(8620009/250000000000 : ℚ),(344800361/10000000000000 : ℚ)⟩, ⟨(1802234823713/10000000000000 : ℚ),(901117411857/5000000000000 : ℚ)⟩, ⟨(1106446969451/10000000000000 : ℚ),(276611742363/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1898544420877/10000000000000 : ℚ),(949272210439/5000000000000 : ℚ)⟩, ⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
      { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-27557261014483/80000000000000 : ℚ)]
        slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (15640429876313/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-692879748751/88000000000000 : ℚ), (-29604709657111/60000000000000 : ℚ), (-5645935445189341/12070000000000000 : ℚ)]
        pairSlope := ![(68379843690211/192500000000000 : ℚ), (3326670605959583/2640000000000000 : ℚ), (122321258481289/94296875000000 : ℚ)]
        pairLower := ![(21/944 : ℚ), (44/83 : ℚ), (1331/3008 : ℚ)]
        pairUpper := ![(147/272 : ℚ), (44/59 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1968375786747/10000000000000 : ℚ),(492093946687/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3554643153707/10000000000000 : ℚ),(888660788427/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(285055927/10000000000000 : ℚ),(35631991/1250000000000 : ℚ)⟩, ⟨(436485795391/2500000000000 : ℚ),(349188636313/2000000000000 : ℚ)⟩, ⟨(531123624189/5000000000000 : ℚ),(1062247248379/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(920509317413/5000000000000 : ℚ),(1841018634827/10000000000000 : ℚ)⟩, ⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-5/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-7780380324919/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (50061072258801/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1818690742394231/128198000000000000 : ℚ), (0 : ℚ), (-411199434279019/6831250000000000 : ℚ)]
        pairSlope := ![(4762024540149/100154687500000 : ℚ), (74792745184131/220000000000000 : ℚ), (53554700856497/106738281250000 : ℚ)]
        pairLower := ![(-8/51 : ℚ), (0 : ℚ), (6/47 : ℚ)]
        pairUpper := ![(785/3008 : ℚ), (44/83 : ℚ), (7001/12032 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228834715437/10000000000000 : ℚ),(114417357719/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(927056893681/10000000000000 : ℚ),(463528446841/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(4205169509/625000000000 : ℚ),(13456542429/2000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(38578395367/10000000000000 : ℚ),(4822299421/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(66487183461/2500000000000 : ℚ),(53189746769/2000000000000 : ℚ)⟩, ⟨(1802234823713/10000000000000 : ℚ),(901117411857/5000000000000 : ℚ)⟩, ⟨(2317501836069/10000000000000 : ℚ),(231750183607/1000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-597448833259/16000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (3803468644393/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(4219717543810933/320495000000000000 : ℚ), (0 : ℚ), (-805230452967041/13662500000000000 : ℚ)]
        pairSlope := ![(449057434606737/10015468750000000 : ℚ), (2634786983089/8000000000000 : ℚ), (104377129096143/213476562500000 : ℚ)]
        pairLower := ![(-8/51 : ℚ), (0 : ℚ), (6/47 : ℚ)]
        pairUpper := ![(785/3008 : ℚ), (44/83 : ℚ), (7001/12032 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42674916661/2000000000000 : ℚ),(106687291653/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864424691907/10000000000000 : ℚ),(216106172977/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(61330920077/10000000000000 : ℚ),(30665460039/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(34805416027/10000000000000 : ℚ),(8701354007/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(124336180649/5000000000000 : ℚ),(248672361299/10000000000000 : ℚ)⟩, ⟨(436485795391/2500000000000 : ℚ),(349188636313/2000000000000 : ℚ)⟩, ⟨(563898849199/2500000000000 : ℚ),(2255595396797/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-5861451958171/40000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (115385354210421/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-2165023418712831/147365000000000000 : ℚ), (0 : ℚ), (-614143622074033/2259000000000000 : ℚ)]
        pairSlope := ![(643441949543529/2302578125000000 : ℚ), (74792745184131/220000000000000 : ℚ), (167785703122619/176484375000000 : ℚ)]
        pairLower := ![(11/204 : ℚ), (0 : ℚ), (65/188 : ℚ)]
        pairUpper := ![(659/1504 : ℚ), (44/83 : ℚ), (4339/6016 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(861978229141/10000000000000 : ℚ),(430989114571/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2136765818711/10000000000000 : ℚ),(267095727339/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3764946401/10000000000000 : ℚ),(1882473201/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(568381416369/10000000000000 : ℚ),(56838141637/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1077510377429/10000000000000 : ℚ),(107751037743/1000000000000 : ℚ)⟩, ⟨(1802234823713/10000000000000 : ℚ),(901117411857/5000000000000 : ℚ)⟩, ⟨(2069144996723/5000000000000 : ℚ),(4138289993447/10000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-11532177045631/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (44922775114679/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-4167108743653497/294730000000000000 : ℚ), (0 : ℚ), (-2043161690990617/7530000000000000 : ℚ)]
        pairSlope := ![(2470601282208903/9210312500000000 : ℚ), (2634786983089/8000000000000 : ℚ), (55338394258553/58828125000000 : ℚ)]
        pairLower := ![(11/204 : ℚ), (0 : ℚ), (65/188 : ℚ)]
        pairUpper := ![(659/1504 : ℚ), (44/83 : ℚ), (4339/6016 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(823726931829/10000000000000 : ℚ),(82372693183/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1020972161697/5000000000000 : ℚ),(408388864679/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1626735439/5000000000000 : ℚ),(3253470879/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(10779723987/200000000000 : ℚ),(538986199351/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1033959053777/10000000000000 : ℚ),(516979526889/5000000000000 : ℚ)⟩, ⟨(436485795391/2500000000000 : ℚ),(349188636313/2000000000000 : ℚ)⟩, ⟨(4071224130747/10000000000000 : ℚ),(1017806032687/2500000000000 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-23392936664157/200000000000000 : ℚ), (-17/10 : ℚ), (-34521036493731/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (100118871964377/200000000000000 : ℚ), (27/10 : ℚ), (204664613571/320000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15601428466920751/1005145000000000000 : ℚ), (-3335634332381/12000000000000 : ℚ), (-1003583059358787/3748000000000000 : ℚ)]
          pairSlope := ![(4191232028451567/15705390625000000 : ℚ), (2867705553763931/3180000000000000 : ℚ), (133480429183743/146406250000000 : ℚ)]
          pairLower := ![(49/816 : ℚ), (53/131 : ℚ), (2207/6016 : ℚ)]
          pairUpper := ![(4597/10912 : ℚ), (53/83 : ℚ), (4081/6016 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203064920551/2000000000000 : ℚ),(253831150689/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(74162127381/400000000000 : ℚ),(927026592263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592200849453/2500000000000 : ℚ),(2368803397813/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5034611777/10000000000000 : ℚ),(2517305889/5000000000000 : ℚ)⟩, ⟨(173757014263/2000000000000 : ℚ),(217196267829/2500000000000 : ℚ)⟩, ⟨(667014331151/10000000000000 : ℚ),(41688395697/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(38761393933/400000000000 : ℚ),(484517424163/5000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(10959448321/31250000000 : ℚ),(3507023462721/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-1833319008071/16000000000000 : ℚ), (-7/4 : ℚ), (-2725001438381/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (38816739298601/80000000000000 : ℚ), (11/4 : ℚ), (49952300360963/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-29987826228701663/2010290000000000000 : ℚ), (-66488431092019/240000000000000 : ℚ), (-312643407350577/1171250000000000 : ℚ)]
          pairSlope := ![(8031759041113533/31410781250000000 : ℚ), (11320613218670441/12720000000000000 : ℚ), (13184599139603/14640625000000 : ℚ)]
          pairLower := ![(49/816 : ℚ), (53/131 : ℚ), (2207/6016 : ℚ)]
          pairUpper := ![(4597/10912 : ℚ), (53/83 : ℚ), (4081/6016 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48660739971/500000000000 : ℚ),(973214799421/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(352879448169/2000000000000 : ℚ),(882198620423/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(567639776829/2500000000000 : ℚ),(2270559107317/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(546765743/1250000000000 : ℚ),(874825189/2000000000000 : ℚ)⟩, ⟨(830352654457/10000000000000 : ℚ),(415176327229/5000000000000 : ℚ)⟩, ⟨(317197601463/5000000000000 : ℚ),(634395202927/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(92804257987/1000000000000 : ℚ),(928042579871/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(214976816401/625000000000 : ℚ),(3439629062417/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-23392936664157/200000000000000 : ℚ), (-17/10 : ℚ), (-24360996977971/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (100118871964377/200000000000000 : ℚ), (27/10 : ℚ), (102707917265169/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7376324554965429/367606000000000000 : ℚ), (-628163763056463/7430000000000000 : ℚ), (-7538287435037369/41330000000000000 : ℚ)]
          pairSlope := ![(1643343251976679/5743843750000000 : ℚ), (118181756796047/232187500000000 : ℚ), (60468866327859/80722656250000 : ℚ)]
          pairLower := ![(399/5456 : ℚ), (3/16 : ℚ), (219/752 : ℚ)]
          pairUpper := ![(649/1504 : ℚ), (71/131 : ℚ), (7637/12032 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143299982223/2000000000000 : ℚ),(179124977779/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(74162127381/400000000000 : ℚ),(927026592263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1901998467873/10000000000000 : ℚ),(950999233937/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(267865057/312500000000 : ℚ),(342867273/400000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(178805529389/5000000000000 : ℚ),(357611058779/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(516965460297/5000000000000 : ℚ),(206786184119/2000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(732688576693/2500000000000 : ℚ),(2930754306773/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-1833319008071/16000000000000 : ℚ), (-7/4 : ℚ), (-9553103333869/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (38816739298601/80000000000000 : ℚ), (11/4 : ℚ), (39850441978523/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3551835487197023/183803000000000000 : ℚ), (-76927500629317/928750000000000 : ℚ), (-3735443213386981/20665000000000000 : ℚ)]
          pairSlope := ![(15768353862753877/57438437500000000 : ℚ), (57487418913149/116093750000000 : ℚ), (14855969582541/20180664062500 : ℚ)]
          pairLower := ![(399/5456 : ℚ), (3/16 : ℚ), (219/752 : ℚ)]
          pairUpper := ![(649/1504 : ℚ), (71/131 : ℚ), (7637/12032 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(341182261923/5000000000000 : ℚ),(682364523847/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(352879448169/2000000000000 : ℚ),(882198620423/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226422965787/1250000000000 : ℚ),(1811383726297/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7520919991/10000000000000 : ℚ),(940114999/1250000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(336219001597/10000000000000 : ℚ),(168109500799/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(495691384771/5000000000000 : ℚ),(991382769543/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(2864894675221/10000000000000 : ℚ),(1432447337611/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-66154941027617/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (192654689620977/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-407802900957282521/3608690000000000000 : ℚ), (-3335634332381/12000000000000 : ℚ), (-32651333061149969/62670000000000000 : ℚ)]
          pairSlope := ![(32227579340517759/56385781250000000 : ℚ), (2867705553763931/3180000000000000 : ℚ), (162388552032097/122402343750000 : ℚ)]
          pairLower := ![(755/3264 : ℚ), (53/131 : ℚ), (12637/24064 : ℚ)]
          pairUpper := ![(3031/5456 : ℚ), (53/83 : ℚ), (2363/3008 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(972866779817/5000000000000 : ℚ),(389146711927/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142707177497/400000000000 : ℚ),(1783839718713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38402664649/2000000000000 : ℚ),(96006661623/5000000000000 : ℚ)⟩, ⟨(173757014263/2000000000000 : ℚ),(217196267829/2500000000000 : ℚ)⟩, ⟨(1756894364453/10000000000000 : ℚ),(878447182227/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1022565782447/5000000000000 : ℚ),(409026312979/2000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(1302992484901/2500000000000 : ℚ),(1042393987921/2000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-26426903721243/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (76145349315387/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-400933061269835109/3608690000000000000 : ℚ), (-66488431092019/240000000000000 : ℚ), (-4114233129294121/7833750000000000 : ℚ)]
          pairSlope := ![(3143314341766797/5638578125000000 : ℚ), (11320613218670441/12720000000000000 : ℚ), (81033596881871/61201171875000 : ℚ)]
          pairLower := ![(755/3264 : ℚ), (53/131 : ℚ), (12637/24064 : ℚ)]
          pairUpper := ![(3031/5456 : ℚ), (53/83 : ℚ), (2363/3008 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1887635980087/10000000000000 : ℚ),(235954497511/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(432644030201/1250000000000 : ℚ),(3461152241609/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22307516211/1250000000000 : ℚ),(178460129689/10000000000000 : ℚ)⟩, ⟨(830352654457/10000000000000 : ℚ),(415176327229/5000000000000 : ℚ)⟩, ⟨(1701215997941/10000000000000 : ℚ),(850607998971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(992948753179/5000000000000 : ℚ),(1985897506359/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(5149454163127/10000000000000 : ℚ),(643681770391/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-54700889550229/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (170919805630041/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-104163805189867851/820982500000000000 : ℚ), (-628163763056463/7430000000000000 : ℚ), (-1478463359716051/3466000000000000 : ℚ)]
          pairSlope := ![(3883815408418407/6413925781250000 : ℚ), (118181756796047/232187500000000 : ℚ), (160588954429197/135390625000000 : ℚ)]
          pairLower := ![(5405/21824 : ℚ), (3/16 : ℚ), (1409/3008 : ℚ)]
          pairUpper := ![(427/752 : ℚ), (71/131 : ℚ), (4551/6016 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(402212423163/2500000000000 : ℚ),(1608849692653/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3165181585741/10000000000000 : ℚ),(1582590792871/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(230900903531/10000000000000 : ℚ),(57725225883/2500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(129035596921/1000000000000 : ℚ),(1290355969211/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2169537159059/10000000000000 : ℚ),(108476857953/500000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(4707142233661/10000000000000 : ℚ),(2353571116831/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-21774558078711/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (67317372016411/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-410342756919202043/3283930000000000000 : ℚ), (-76927500629317/928750000000000 : ℚ), (-7427020349999737/17330000000000000 : ℚ)]
          pairSlope := ![(6069963113248793/10262281250000000 : ℚ), (57487418913149/116093750000000 : ℚ), (3195599436813/2707812500000 : ℚ)]
          pairLower := ![(5405/21824 : ℚ), (3/16 : ℚ), (1409/3008 : ℚ)]
          pairUpper := ![(427/752 : ℚ), (71/131 : ℚ), (4551/6016 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1555325577049/10000000000000 : ℚ),(31106511541/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15299402731/50000000000 : ℚ),(3059880546201/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(215337020473/10000000000000 : ℚ),(107668510237/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(124234207311/1000000000000 : ℚ),(1242342073111/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8238300503/39062500000 : ℚ),(2109004928769/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(232095797103/500000000000 : ℚ),(4641915942061/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (1/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (5/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-123194132776573/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (56993725384731/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-342806848776944137/2134250000000000000 : ℚ), (-1544057061177433/1906000000000000 : ℚ), (-411580946428477/524000000000000 : ℚ)]
        pairSlope := ![(3090284213859941/4168457031250000 : ℚ), (2027680897671097/1191250000000000 : ℚ), (209171915001751/122812500000000 : ℚ)]
        pairLower := ![(117/472 : ℚ), (47/67 : ℚ), (1893/3008 : ℚ)]
        pairUpper := ![(5767/8672 : ℚ), (97/118 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113229901449/312500000000 : ℚ),(3623356846369/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2638598397441/5000000000000 : ℚ),(5277196794883/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(115725331827/5000000000000 : ℚ),(46290132731/2000000000000 : ℚ)⟩, ⟨(1919695087233/5000000000000 : ℚ),(3839390174467/10000000000000 : ℚ)⟩, ⟨(715972794287/2500000000000 : ℚ),(2863891177149/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1661930454779/5000000000000 : ℚ),(3323860909559/10000000000000 : ℚ)⟩, ⟨(2945589798931/5000000000000 : ℚ),(5891179597863/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-49782251461597/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (113936103174707/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-169800147463452867/1067125000000000000 : ℚ), (-1568027534006383/1906000000000000 : ℚ), (-522447703314737/655000000000000 : ℚ)]
        pairSlope := ![(6077599629918699/8336914062500000 : ℚ), (8150325562840751/4765000000000000 : ℚ), (105133835829551/61406250000000 : ℚ)]
        pairLower := ![(117/472 : ℚ), (47/67 : ℚ), (1893/3008 : ℚ)]
        pairUpper := ![(5767/8672 : ℚ), (97/118 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1777937552199/5000000000000 : ℚ),(3555875104399/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1294728445167/2500000000000 : ℚ),(5178913780669/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(215859230009/10000000000000 : ℚ),(21585923001/1000000000000 : ℚ)⟩, ⟨(1885964033569/5000000000000 : ℚ),(3771928067139/10000000000000 : ℚ)⟩, ⟨(1399168937539/5000000000000 : ℚ),(2798337875079/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3256749657137/10000000000000 : ℚ),(1628374828569/5000000000000 : ℚ)⟩, ⟨(1166747139501/2000000000000 : ℚ),(2916867848753/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-62860313413361/200000000000000 : ℚ), (-17/10 : ℚ), (-91926657043637/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (186556670808453/200000000000000 : ℚ), (27/10 : ℚ), (1895965967817/1600000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-81962230600061179/569278000000000000 : ℚ), (-108573400260401/160000000000000 : ℚ), (-3390306488566127/5637000000000000 : ℚ)]
          pairSlope := ![(1803656894484021/2779677734375000 : ℚ), (12967371703815459/8480000000000000 : ℚ), (158423360998231/110097656250000 : ℚ)]
          pairLower := ![(573/2168 : ℚ), (53/83 : ℚ), (859/1504 : ℚ)]
          pairUpper := ![(1913/3264 : ℚ), (53/67 : ℚ), (19381/24064 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(675931301791/2500000000000 : ℚ),(540745041433/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3454753163119/10000000000000 : ℚ),(43184414539/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4388810110687/10000000000000 : ℚ),(137150315959/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(27520570279/1000000000000 : ℚ),(275205702791/10000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(440800806173/2000000000000 : ℚ),(1102002015433/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1181612341003/5000000000000 : ℚ),(2363224682007/10000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(2787356919669/5000000000000 : ℚ),(5574713839339/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-25087055508533/80000000000000 : ℚ), (-7/4 : ℚ), (-36946335844429/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (73665430982253/80000000000000 : ℚ), (11/4 : ℚ), (18848650221533/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-80886226151771339/569278000000000000 : ℚ), (-2198215967603/3200000000000 : ℚ), (-34258118636756321/56370000000000000 : ℚ)]
          pairSlope := ![(14121179071856499/22237421875000000 : ℚ), (6495322612120513/4240000000000000 : ℚ), (6338567459539/4403906250000 : ℚ)]
          pairLower := ![(573/2168 : ℚ), (53/83 : ℚ), (859/1504 : ℚ)]
          pairUpper := ![(1913/3264 : ℚ), (53/67 : ℚ), (19381/24064 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1319511994443/5000000000000 : ℚ),(2639023988887/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(3348428681011/10000000000000 : ℚ),(837107170253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4283784141257/10000000000000 : ℚ),(2141892070629/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128745542211/5000000000000 : ℚ),(257491084423/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(1071567800833/5000000000000 : ℚ),(2143135601667/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(115046459813/500000000000 : ℚ),(2300929196261/10000000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(5514714037591/10000000000000 : ℚ),(689339254699/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-125521976090147/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (288347225478147/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-30706901528821247/105200000000000000 : ℚ), (-108573400260401/160000000000000 : ℚ), (-154909624238913/184720000000000 : ℚ)]
          pairSlope := ![(3114068737375471/3287500000000000 : ℚ), (12967371703815459/8480000000000000 : ℚ), (158133637545759/90195312500000 : ℚ)]
          pairLower := ![(3407/8672 : ℚ), (53/83 : ℚ), (4081/6016 : ℚ)]
          pairUpper := ![(369/544 : ℚ), (53/67 : ℚ), (10471/12032 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3691822826179/10000000000000 : ℚ),(184591141309/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266988171739/500000000000 : ℚ),(5339763434781/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(802569652577/10000000000000 : ℚ),(401284826289/5000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(10959448321/31250000000 : ℚ),(3507023462721/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3506341076389/10000000000000 : ℚ),(350634107639/1000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(6871568942417/10000000000000 : ℚ),(3435784471209/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-405924079977/640000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (23065381131023/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-122587049710074193/420800000000000000 : ℚ), (-2198215967603/3200000000000 : ℚ), (-3936211201765121/4618000000000000 : ℚ)]
          pairSlope := ![(12314539985986289/13150000000000000 : ℚ), (6495322612120513/4240000000000000 : ℚ), (159064995975923/90195312500000 : ℚ)]
          pairLower := ![(3407/8672 : ℚ), (53/83 : ℚ), (4081/6016 : ℚ)]
          pairUpper := ![(369/544 : ℚ), (53/67 : ℚ), (10471/12032 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72486442853/200000000000 : ℚ),(3624322142651/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163816627351/312500000000 : ℚ),(5242132075233/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(95742638131/1250000000000 : ℚ),(765941105049/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(214976816401/625000000000 : ℚ),(3439629062417/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(137557895871/400000000000 : ℚ),(429868424597/1250000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(272959627157/400000000000 : ℚ),(3411995339463/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (5/8 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (5/8 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-167625063169663/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (69189363382887/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-561181168561370979/1347065000000000000 : ℚ), (-2211051916958817/2186000000000000 : ℚ), (-584234286293963/580000000000000 : ℚ)]
        pairSlope := ![(12211763205962741/10523945312500000 : ℚ), (2664156378640939/1366250000000000 : ℚ), (79945250050457/40781250000000 : ℚ)]
        pairLower := ![(447/944 : ℚ), (53/67 : ℚ), (4455/6016 : ℚ)]
        pairUpper := ![(12779/17344 : ℚ), (203/236 : ℚ), (117/128 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4930148916753/10000000000000 : ℚ),(2465074458377/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1601605633863/2500000000000 : ℚ),(6406422535453/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1328635731329/10000000000000 : ℚ),(132863573133/1000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(2221916236089/5000000000000 : ℚ),(4443832472179/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(876735374721/2000000000000 : ℚ),(2191838436803/5000000000000 : ℚ)⟩, ⟨(1664626879159/2500000000000 : ℚ),(6658507516637/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-68124024439517/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (139107479892293/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-11269213957668207/26941300000000000 : ℚ), (-5635982078708571/5465000000000000 : ℚ), (-595767933694129/580000000000000 : ℚ)]
        pairSlope := ![(1942565690314421/1683831250000000 : ℚ), (5375425451258801/2732500000000000 : ℚ), (80675539228409/40781250000000 : ℚ)]
        pairLower := ![(447/944 : ℚ), (53/67 : ℚ), (4455/6016 : ℚ)]
        pairUpper := ![(12779/17344 : ℚ), (203/236 : ℚ), (117/128 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2433000872839/5000000000000 : ℚ),(4866001745679/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6323067267831/10000000000000 : ℚ),(790383408479/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1279890172199/10000000000000 : ℚ),(6399450861/50000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(4377585852691/10000000000000 : ℚ),(1094396463173/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(33728415933/78125000000 : ℚ),(172689489577/400000000000 : ℚ)⟩, ⟨(3304274360087/5000000000000 : ℚ),(264341948807/400000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-202170279773099/200000000000000 : ℚ)]
        slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (389266978511097/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-355765963757203561/568555000000000000 : ℚ), (-356622454915967/308750000000000 : ℚ), (-6507772730585387/5670000000000000 : ℚ)]
        pairSlope := ![(10452207752605969/7106937500000000 : ℚ), (41874402820357/19760000000000 : ℚ), (70444038009497/33222656250000 : ℚ)]
        pairLower := ![(1107/1888 : ℚ), (56/67 : ℚ), (9579/12032 : ℚ)]
        pairUpper := ![(1753/2168 : ℚ), (53/59 : ℚ), (15/16 : ℚ)]
        anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5946184699207/10000000000000 : ℚ),(743273087401/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1441729550041/2000000000000 : ℚ),(3604323875103/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(591470668033/2500000000000 : ℚ),(2365882672133/10000000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(1350804048849/2500000000000 : ℚ),(5403216195397/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5634444731237/10000000000000 : ℚ),(2817222365619/5000000000000 : ℚ)⟩, ⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
      { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-16489810163699/16000000000000 : ℚ)]
        slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (157070893649857/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-359725322184985379/568555000000000000 : ℚ), (-583206617053251/494000000000000 : ℚ), (-6651638480320891/5670000000000000 : ℚ)]
        pairSlope := ![(40863601378328/27761474609375 : ℚ), (5293484066044177/2470000000000000 : ℚ), (5699782936907/2657812500000 : ℚ)]
        pairLower := ![(1107/1888 : ℚ), (56/67 : ℚ), (9579/12032 : ℚ)]
        pairUpper := ![(1753/2168 : ℚ), (53/59 : ℚ), (15/16 : ℚ)]
        anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1177843583121/2000000000000 : ℚ),(2944608957803/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7139586074993/10000000000000 : ℚ),(3569793037497/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2303565072741/10000000000000 : ℚ),(1151782536371/5000000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(5341970218901/10000000000000 : ℚ),(2670985109451/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5574902227301/10000000000000 : ℚ),(2787451113651/5000000000000 : ℚ)⟩, ⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-153779489879307/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (327669234483339/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-37651238318304163/85910000000000000 : ℚ), (-556344414361551/617500000000000 : ℚ), (-43537340991713849/47710000000000000 : ℚ)]
        pairSlope := ![(4815858940404073/4027031250000000 : ℚ), (8966838819872727/4940000000000000 : ℚ), (86151813823377/46591796875000 : ℚ)]
        pairLower := ![(2103/4336 : ℚ), (62/83 : ℚ), (2105/3008 : ℚ)]
        pairUpper := ![(813/1088 : ℚ), (56/67 : ℚ), (21611/24064 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4522926172919/10000000000000 : ℚ),(113073154323/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(758493598341/1250000000000 : ℚ),(6067948786729/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(708753149939/5000000000000 : ℚ),(1417506299879/10000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(190721884203/500000000000 : ℚ),(3814437684061/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(910702337519/2000000000000 : ℚ),(1138377921899/2500000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(3740236157421/5000000000000 : ℚ),(7480472314843/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-62397388572341/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (131547762977103/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-113513561141550377/257730000000000000 : ℚ), (-2264216278800003/2470000000000000 : ℚ), (-44320198133941997/47710000000000000 : ℚ)]
        pairSlope := ![(7188111685129913/6040546875000000 : ℚ), (9027263630901251/4940000000000000 : ℚ), (21698758399751/11647949218750 : ℚ)]
        pairLower := ![(2103/4336 : ℚ), (62/83 : ℚ), (2105/3008 : ℚ)]
        pairUpper := ![(813/1088 : ℚ), (56/67 : ℚ), (21611/24064 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2228478163297/5000000000000 : ℚ),(891391265319/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2989721885843/5000000000000 : ℚ),(5979443771687/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(683569224869/5000000000000 : ℚ),(1367138449739/10000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(234185097497/625000000000 : ℚ),(3746961559953/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(560956973307/1250000000000 : ℚ),(4487655786457/10000000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(930045905627/1250000000000 : ℚ),(7440367245017/10000000000000 : ℚ)⟩] }
    )
    (.split 1 (11/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-193177250787453/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (378272913632073/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6986946421999917073/10870330000000000000 : ℚ), (-814376804565889/743000000000000 : ℚ), (-19258382934267229/17535000000000000 : ℚ)]
          pairSlope := ![(20296561527694613/13587912500000000 : ℚ), (15233640556660599/7430000000000000 : ℚ), (70670446307413/34248046875000 : ℚ)]
          pairLower := ![(5163/8672 : ℚ), (301/367 : ℚ), (18773/24064 : ℚ)]
          pairUpper := ![(3751/4616 : ℚ), (59/67 : ℚ), (2785/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177552620209/312500000000 : ℚ),(5681683846689/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7005053956149/10000000000000 : ℚ),(140101079123/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2465549412943/10000000000000 : ℚ),(154096838309/625000000000 : ℚ)⟩, ⟨(1463764375587/2500000000000 : ℚ),(5855057502349/10000000000000 : ℚ)⟩, ⟨(5115025761467/10000000000000 : ℚ),(1278756440367/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2855284693209/5000000000000 : ℚ),(5710569386419/10000000000000 : ℚ)⟩, ⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(324891151833/400000000000 : ℚ),(4061139397913/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-78715159299697/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (152506180570491/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7067954804433765769/10870330000000000000 : ℚ), (-133050717413157/118880000000000 : ℚ), (-39336725251880827/35070000000000000 : ℚ)]
          pairSlope := ![(10161306602406453/6793956250000000 : ℚ), (30781833149254487/14860000000000000 : ℚ), (35709907109503/17124023437500 : ℚ)]
          pairLower := ![(5163/8672 : ℚ), (301/367 : ℚ), (18773/24064 : ℚ)]
          pairUpper := ![(3751/4616 : ℚ), (59/67 : ℚ), (2785/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1405627844637/2500000000000 : ℚ),(5622511378549/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173302477921/250000000000 : ℚ),(6932099116841/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(37538151229/156250000000 : ℚ),(2402441678657/10000000000000 : ℚ)⟩, ⟨(231892219597/400000000000 : ℚ),(2898652744963/5000000000000 : ℚ)⟩, ⟨(2525957986241/5000000000000 : ℚ),(5051915972483/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2825813400803/5000000000000 : ℚ),(5651626801607/10000000000000 : ℚ)⟩, ⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(4045528501539/5000000000000 : ℚ),(8091057003079/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-173881278386433/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (354021129234531/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-919759921879009169/1548310000000000000 : ℚ), (-43237724342384701/41430000000000000 : ℚ), (-1390203309772507/1395000000000000 : ℚ)]
            pairSlope := ![(34114283071365699/24192343750000000 : ℚ), (41194737171591089/20715000000000000 : ℚ), (10555954208377/5449218750000 : ℚ)]
            pairLower := ![(11061/18464 : ℚ), (133/166 : ℚ), (4597/6016 : ℚ)]
            pairUpper := ![(623/816 : ℚ), (319/367 : ℚ), (10589/12032 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2557077623329/5000000000000 : ℚ),(5114155246659/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1638986709419/2500000000000 : ℚ),(6555946837677/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1253531427297/5000000000000 : ℚ),(501412570919/2000000000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(967341948677/2000000000000 : ℚ),(2418354871693/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1206408271017/2500000000000 : ℚ),(4825633084069/10000000000000 : ℚ)⟩, ⟨(3424573369157/5000000000000 : ℚ),(1369829347663/2000000000000 : ℚ)⟩, ⟨(1416531489459/2000000000000 : ℚ),(55333261307/78125000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-14142912777901/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (142450844501823/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-928866597237832819/1548310000000000000 : ℚ), (-44110742746764401/41430000000000000 : ℚ), (-62985307262157/62000000000000 : ℚ)]
            pairSlope := ![(34095714699281661/24192343750000000 : ℚ), (1663317137910253/828600000000000 : ℚ), (295770041247/151367187500 : ℚ)]
            pairLower := ![(11061/18464 : ℚ), (133/166 : ℚ), (4597/6016 : ℚ)]
            pairUpper := ![(623/816 : ℚ), (319/367 : ℚ), (10589/12032 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252552013891/500000000000 : ℚ),(5051040277821/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3237519193223/5000000000000 : ℚ),(6475038386447/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9545500111/39062500000 : ℚ),(2443648028417/10000000000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(298255442141/625000000000 : ℚ),(4772087074257/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2380478131151/5000000000000 : ℚ),(4760956262303/10000000000000 : ℚ)⟩, ⟨(3400656029771/5000000000000 : ℚ),(6801312059543/10000000000000 : ℚ)⟩, ⟨(879694966327/1250000000000 : ℚ),(7037559730617/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-201403781774409/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (388337088087369/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1380768169728851781/1826570000000000000 : ℚ), (-43237724342384701/41430000000000000 : ℚ), (-1091062054171417/933200000000000 : ℚ)]
            pairSlope := ![(23320019885327041/14270078125000000 : ℚ), (41194737171591089/20715000000000000 : ℚ), (19490373987609/9113281250000 : ℚ)]
            pairLower := ![(49535/73856 : ℚ), (133/166 : ℚ), (19807/24064 : ℚ)]
            pairUpper := ![(111/136 : ℚ), (319/367 : ℚ), (5535/6016 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2961820320211/5000000000000 : ℚ),(5923640640423/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7191427557173/10000000000000 : ℚ),(3595713778587/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3401114385081/10000000000000 : ℚ),(1700557192541/5000000000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(5911768011339/10000000000000 : ℚ),(295588400567/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(577852491473/1000000000000 : ℚ),(5778524914731/10000000000000 : ℚ)⟩, ⟨(3424573369157/5000000000000 : ℚ),(1369829347663/2000000000000 : ℚ)⟩, ⟨(3992606026287/5000000000000 : ℚ),(319408482103/400000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-82130680158349/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (156684656730613/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-70025743582441293/91328500000000000 : ℚ), (-44110742746764401/41430000000000000 : ℚ), (-27886806561568261/23330000000000000 : ℚ)]
            pairSlope := ![(11703472753414981/7135039062500000 : ℚ), (1663317137910253/828600000000000 : ℚ), (9858291820271/4556640625000 : ℚ)]
            pairLower := ![(49535/73856 : ℚ), (133/166 : ℚ), (19807/24064 : ℚ)]
            pairUpper := ![(111/136 : ℚ), (319/367 : ℚ), (5535/6016 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2933238577083/5000000000000 : ℚ),(5866477154167/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7122029851391/10000000000000 : ℚ),(27820429107/39062500000 : ℚ)⟩]
            lowerPowers := ![⟨(3333861528049/10000000000000 : ℚ),(66677230561/200000000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(1463625394313/2500000000000 : ℚ),(5854501577253/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5720133880667/10000000000000 : ℚ),(1430033470167/2500000000000 : ℚ)⟩, ⟨(3400656029771/5000000000000 : ℚ),(6801312059543/10000000000000 : ℚ)⟩, ⟨(3976005237591/5000000000000 : ℚ),(7952010475183/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (1/8 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (5/8 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (5/8 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-62860313413361/200000000000000 : ℚ), (-17/10 : ℚ), (-77273576278823/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (186556670808453/200000000000000 : ℚ), (27/10 : ℚ), (212451545032677/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-551661282378914861/3538690000000000000 : ℚ), (-11269979178025711/22290000000000000 : ℚ), (-7811185052974049/15755000000000000 : ℚ)]
        pairSlope := ![(37356581798934387/55292031250000000 : ℚ), (14331167378605877/11145000000000000 : ℚ), (990838686037/769287109375 : ℚ)]
        pairLower := ![(113/408 : ℚ), (71/131 : ℚ), (1543/3008 : ℚ)]
        pairUpper := ![(12983/21824 : ℚ), (62/83 : ℚ), (9323/12032 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2272752243493/10000000000000 : ℚ),(1136376121747/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3454753163119/10000000000000 : ℚ),(43184414539/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157371514839/400000000000 : ℚ),(3842077999/9765625000 : ℚ)⟩]
        lowerPowers := ![⟨(156134674211/5000000000000 : ℚ),(312269348423/10000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(1649065303521/10000000000000 : ℚ),(824532651761/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2460310392579/10000000000000 : ℚ),(123015519629/500000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(5022133170881/10000000000000 : ℚ),(2511066585441/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-25087055508533/80000000000000 : ℚ), (-7/4 : ℚ), (-6191479289413/16000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (73665430982253/80000000000000 : ℚ), (11/4 : ℚ), (84211831509597/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-272537803297924311/1769345000000000000 : ℚ), (-2837621075510629/5572500000000000 : ℚ), (-3146844684400137/6302000000000000 : ℚ)]
        pairSlope := ![(36597427736049939/55292031250000000 : ℚ), (7143386888074099/5572500000000000 : ℚ), (31617407411013/24617187500000 : ℚ)]
        pairLower := ![(113/408 : ℚ), (71/131 : ℚ), (1543/3008 : ℚ)]
        pairUpper := ![(12983/21824 : ℚ), (62/83 : ℚ), (9323/12032 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13820266271/62500000000 : ℚ),(2211242603361/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(3348428681011/10000000000000 : ℚ),(837107170253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3827810523163/10000000000000 : ℚ),(956952630791/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(58570680077/2000000000000 : ℚ),(146426700193/5000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(199366540063/1250000000000 : ℚ),(318986464101/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1198621161007/5000000000000 : ℚ),(479448464403/2000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(4958486300399/10000000000000 : ℚ),(12396215751/25000000000 : ℚ)⟩] }
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-51945105610961/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (165446414276751/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-626113744745739829/4713530000000000000 : ℚ), (-30779463796623/130000000000000 : ℚ), (-3698155227506771/10270000000000000 : ℚ)]
          pairSlope := ![(5363451470596747/9206113281250000 : ℚ), (1332677002721/1625000000000 : ℚ), (10568542390773/10029296875000 : ℚ)]
          pairLower := ![(783/2728 : ℚ), (3/8 : ℚ), (171/376 : ℚ)]
          pairUpper := ![(3109/6016 : ℚ), (80/131 : ℚ), (33185/48128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30555944477/200000000000 : ℚ),(1527797223851/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1531911243303/5000000000000 : ℚ),(3063822486607/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171928143537/5000000000000 : ℚ),(13754251483/400000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(595733909511/5000000000000 : ℚ),(1191467819023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(841230130259/5000000000000 : ℚ),(1682460260519/10000000000000 : ℚ)⟩, ⟨(660161928957/2500000000000 : ℚ),(2640647715829/10000000000000 : ℚ)⟩, ⟨(3664956463671/10000000000000 : ℚ),(458119557959/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-4131557998643/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (65099310084523/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-616005429738296737/4713530000000000000 : ℚ), (-22354264845191/95000000000000 : ℚ), (-1566528955391239/4345000000000000 : ℚ)]
          pairSlope := ![(4182351396674891/7364890625000000 : ℚ), (9585391748387/11875000000000 : ℚ), (2216248277537/2121582031250 : ℚ)]
          pairLower := ![(783/2728 : ℚ), (3/8 : ℚ), (171/376 : ℚ)]
          pairUpper := ![(3109/6016 : ℚ), (80/131 : ℚ), (33185/48128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(295111285617/2000000000000 : ℚ),(737778214043/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184941221831/625000000000 : ℚ),(2959059549297/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6461046027/200000000000 : ℚ),(323052301351/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(229088203061/2000000000000 : ℚ),(572720507653/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(325567058303/2000000000000 : ℚ),(406958822879/2500000000000 : ℚ)⟩, ⟨(2576329469061/10000000000000 : ℚ),(1288164734531/5000000000000 : ℚ)⟩, ⟨(3597460386197/10000000000000 : ℚ),(1798730193099/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-78099032059249/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (213877651850217/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-527521642163236453/2134450000000000000 : ℚ), (-40470663243347/110375000000000 : ℚ), (-24822306836929041/49990000000000000 : ℚ)]
          pairSlope := ![(27767024238117131/33350781250000000 : ℚ), (14597406819579/13796875000000 : ℚ), (24847284509467/19527343750000 : ℚ)]
          pairLower := ![(4299/10912 : ℚ), (15/32 : ℚ), (807/1504 : ℚ)]
          pairUpper := ![(1811/3008 : ℚ), (89/131 : ℚ), (17911/24064 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1148515177341/5000000000000 : ℚ),(2297030354683/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(792139451297/2000000000000 : ℚ),(1980348628243/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6317428967/78125000000 : ℚ),(808630907777/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(46551040697/250000000000 : ℚ),(1862041627881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2541146302929/10000000000000 : ℚ),(254114630293/1000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(901073953437/2000000000000 : ℚ),(2252684883593/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-31294248318127/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (84793796928203/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-262260843426352151/1067225000000000000 : ℚ), (-202629642605039/551875000000000 : ℚ), (-3123980145568443/6248750000000000 : ℚ)]
          pairSlope := ![(27336541347064609/33350781250000000 : ℚ), (289413646415867/275937500000000 : ℚ), (61907540190601/48818359375000 : ℚ)]
          pairLower := ![(4299/10912 : ℚ), (15/32 : ℚ), (807/1504 : ℚ)]
          pairUpper := ![(1811/3008 : ℚ), (89/131 : ℚ), (17911/24064 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2235303451293/10000000000000 : ℚ),(1117651725647/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120445734273/312500000000 : ℚ),(3854263496737/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(771833263759/10000000000000 : ℚ),(9647915797/125000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1804972837751/10000000000000 : ℚ),(225621604719/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1238744402113/5000000000000 : ℚ),(2477488804227/10000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(4439336250117/10000000000000 : ℚ),(2219668125059/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-112535240276243/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (10767420242667/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-61148846132573021/194900000000000000 : ℚ), (-11269979178025711/22290000000000000 : ℚ), (-2407321465023887/3236250000000000 : ℚ)]
        pairSlope := ![(6006161200304793/6090625000000000 : ℚ), (14331167378605877/11145000000000000 : ℚ), (165218783181883/101132812500000 : ℚ)]
        pairLower := ![(667/1632 : ℚ), (71/131 : ℚ), (7637/12032 : ℚ)]
        pairUpper := ![(7517/10912 : ℚ), (62/83 : ℚ), (5113/6016 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3309860008123/10000000000000 : ℚ),(827465002031/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1246229194753/2500000000000 : ℚ),(4984916779013/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(892884604313/10000000000000 : ℚ),(446442302157/5000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(732688576693/2500000000000 : ℚ),(2930754306773/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3655767106897/10000000000000 : ℚ),(1827883553449/5000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(6446047565961/10000000000000 : ℚ),(3223023782981/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-45398891288279/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (4297819481593/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-488816148579220443/1559200000000000000 : ℚ), (-2837621075510629/5572500000000000 : ℚ), (-1627779905008387/2157500000000000 : ℚ)]
        pairSlope := ![(47554903885035459/48725000000000000 : ℚ), (7143386888074099/5572500000000000 : ℚ), (27643421177377/16855468750000 : ℚ)]
        pairLower := ![(667/1632 : ℚ), (71/131 : ℚ), (7637/12032 : ℚ)]
        pairUpper := ![(7517/10912 : ℚ), (62/83 : ℚ), (5113/6016 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3242777949161/10000000000000 : ℚ),(1621388974581/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4883885774537/10000000000000 : ℚ),(2441942887269/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(213454653523/2500000000000 : ℚ),(853818614093/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(2864894675221/10000000000000 : ℚ),(1432447337611/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3588273440441/10000000000000 : ℚ),(1794136720221/5000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(6393842059567/10000000000000 : ℚ),(399615128723/625000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-20085727022507/40000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (250569647023563/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-470132330677898489/1416500000000000000 : ℚ), (-10000038279849/36250000000000 : ℚ), (-9402096379552381/14345000000000000 : ℚ)]
        pairSlope := ![(45055922531576517/44265625000000000 : ℚ), (33508423676141/36250000000000 : ℚ), (21264314116327/14008789062500 : ℚ)]
        pairLower := ![(4597/10912 : ℚ), (3/8 : ℚ), (889/1504 : ℚ)]
        pairUpper := ![(1049/1504 : ℚ), (89/131 : ℚ), (9981/12032 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2953783385661/10000000000000 : ℚ),(1476891692831/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(580022331073/1250000000000 : ℚ),(928035729717/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(38761393933/400000000000 : ℚ),(484517424163/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(483610356169/2000000000000 : ℚ),(1209025890423/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(945071505049/2500000000000 : ℚ),(3780286020197/10000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(6037509502773/10000000000000 : ℚ),(3018754751387/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-40429547084217/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (19960874998383/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-235106862604874959/708250000000000000 : ℚ), (-54851784145027/199375000000000 : ℚ), (-9515520886123711/14345000000000000 : ℚ)]
        pairSlope := ![(11157809235214851/11066406250000000 : ℚ), (91049829891531/99687500000000 : ℚ), (170424098468361/112070312500000 : ℚ)]
        pairLower := ![(4597/10912 : ℚ), (3/8 : ℚ), (889/1504 : ℚ)]
        pairUpper := ![(1049/1504 : ℚ), (89/131 : ℚ), (9981/12032 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180489049483/625000000000 : ℚ),(2887824791729/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283535156227/625000000000 : ℚ),(4536562499633/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(92804257987/1000000000000 : ℚ),(928042579871/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(471062235357/2000000000000 : ℚ),(1177655588393/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1856397808961/5000000000000 : ℚ),(3712795617923/10000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(747669478131/1250000000000 : ℚ),(5981355825049/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (7/8 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (7/8 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-124585972660523/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (11479661472969/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-37460498168124437/95027500000000000 : ℚ), (-4963801003779901/6622500000000000 : ℚ), (-29500128205671337/39470000000000000 : ℚ)]
          pairSlope := ![(3265373800850937/2969609375000000 : ℚ), (10738873457695219/6622500000000000 : ℚ), (125369424833757/77089843750000 : ℚ)]
          pairLower := ![(403/816 : ℚ), (89/131 : ℚ), (3965/6016 : ℚ)]
          pairUpper := ![(2705/3968 : ℚ), (133/166 : ℚ), (19807/24064 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3664293313543/10000000000000 : ℚ),(458036664193/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5314658089337/10000000000000 : ℚ),(2657329044669/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1488538925339/10000000000000 : ℚ),(74426946267/500000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(405541680051/1250000000000 : ℚ),(3244333440409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(444240499827/1250000000000 : ℚ),(3553923998617/10000000000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(5911768011339/10000000000000 : ℚ),(295588400567/500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-50355163540763/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (114768777569809/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2347175611298003/5939218750000000 : ℚ), (-1006734218488813/1324500000000000 : ℚ), (-29917581048684979/39470000000000000 : ℚ)]
          pairSlope := ![(202520002890891/185600585937500 : ℚ), (10776007457071271/6622500000000000 : ℚ), (12582365034497/7708984375000 : ℚ)]
          pairLower := ![(403/816 : ℚ), (89/131 : ℚ), (3965/6016 : ℚ)]
          pairUpper := ![(2705/3968 : ℚ), (133/166 : ℚ), (19807/24064 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3596797395767/10000000000000 : ℚ),(449599674471/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5216762616809/10000000000000 : ℚ),(521676261681/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1436947629631/10000000000000 : ℚ),(22452306713/156250000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(1588701316871/5000000000000 : ℚ),(3177402633743/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3486485925807/10000000000000 : ℚ),(217905370363/625000000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(1463625394313/2500000000000 : ℚ),(5854501577253/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-158017466294169/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (333326238009147/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-48773786533833519/85730000000000000 : ℚ), (-4963801003779901/6622500000000000 : ℚ), (-1066810231082397/1105000000000000 : ℚ)]
          pairSlope := ![(184041782455131/133953125000000 : ℚ), (10738873457695219/6622500000000000 : ℚ), (82115704033/43164062500 : ℚ)]
          pairLower := ![(1913/3264 : ℚ), (89/131 : ℚ), (17911/24064 : ℚ)]
          pairUpper := ![(1499/1984 : ℚ), (133/166 : ℚ), (10613/12032 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2323786269031/5000000000000 : ℚ),(4647572538063/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77158851391/125000000000 : ℚ),(6172708111281/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1181612341003/5000000000000 : ℚ),(2363224682007/10000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(901073953437/2000000000000 : ℚ),(2252684883593/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2345696986513/5000000000000 : ℚ),(4691393973027/10000000000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(1425216745137/2000000000000 : ℚ),(3563041862843/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-64149272322839/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (133886239503863/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-24609450258183147/42865000000000000 : ℚ), (-1006734218488813/1324500000000000 : ℚ), (-8151898332290533/8287500000000000 : ℚ)]
          pairSlope := ![(1838046572039469/1339531250000000 : ℚ), (10776007457071271/6622500000000000 : ℚ), (62091108004027/32373046875000 : ℚ)]
          pairLower := ![(1913/3264 : ℚ), (89/131 : ℚ), (17911/24064 : ℚ)]
          pairUpper := ![(1499/1984 : ℚ), (133/166 : ℚ), (10613/12032 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4582090880201/10000000000000 : ℚ),(2291045440101/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3042869079633/5000000000000 : ℚ),(6085738159267/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(115046459813/500000000000 : ℚ),(2300929196261/10000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(4439336250117/10000000000000 : ℚ),(2219668125059/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2313049400179/5000000000000 : ℚ),(4626098800359/10000000000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(7081511058799/10000000000000 : ℚ),(17703777647/25000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-164371231866917/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (341703329816133/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-279196866639560413/462415000000000000 : ℚ), (-3624893113884427/3890000000000000 : ℚ), (-1944730232206217/2093750000000000 : ℚ)]
          pairSlope := ![(160852086360966/112894287109375 : ℚ), (7220570225499593/3890000000000000 : ℚ), (7594895323393/4089355468750 : ℚ)]
          pairLower := ![(983/1632 : ℚ), (98/131 : ℚ), (8809/12032 : ℚ)]
          pairUpper := ![(4193/5456 : ℚ), (71/83 : ℚ), (2621/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1208611999021/2500000000000 : ℚ),(966889599217/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6327839441039/10000000000000 : ℚ),(79097993013/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2544193163073/10000000000000 : ℚ),(1272096581537/5000000000000 : ℚ)⟩, ⟨(2283746582351/5000000000000 : ℚ),(4567493164703/10000000000000 : ℚ)⟩, ⟨(4309131268983/10000000000000 : ℚ),(538641408623/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(4911977310529/10000000000000 : ℚ),(491197731053/1000000000000 : ℚ)⟩, ⟨(52477927973/80000000000 : ℚ),(3279870498313/5000000000000 : ℚ)⟩, ⟨(6894627549287/10000000000000 : ℚ),(861828443661/1250000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-66777399235663/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (137351277774843/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-564094063172458823/924830000000000000 : ℚ), (-5535859061894347/5835000000000000 : ℚ), (-7919948928502447/8375000000000000 : ℚ)]
          pairSlope := ![(8233666981123617/5780187500000000 : ℚ), (5455612326032801/2917500000000000 : ℚ), (61213755535051/32714843750000 : ℚ)]
          pairLower := ![(983/1632 : ℚ), (98/131 : ℚ), (8809/12032 : ℚ)]
          pairUpper := ![(4193/5456 : ℚ), (71/83 : ℚ), (2621/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4769814231117/10000000000000 : ℚ),(2384907115559/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(780404987357/1250000000000 : ℚ),(6243239898857/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2480514381853/10000000000000 : ℚ),(1240257190927/5000000000000 : ℚ)⟩, ⟨(4501690624413/10000000000000 : ℚ),(2250845312207/5000000000000 : ℚ)⟩, ⟨(4242473747059/10000000000000 : ℚ),(212123687353/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(605966883161/1250000000000 : ℚ),(4847735065289/10000000000000 : ℚ)⟩, ⟨(6508721738561/10000000000000 : ℚ),(3254360869281/5000000000000 : ℚ)⟩, ⟨(10955703053/16000000000 : ℚ),(3423657204063/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-193909793591071/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (379175446174203/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2526400490357129079/3281830000000000000 : ℚ), (-3624893113884427/3890000000000000 : ℚ), (-61743407832138917/55410000000000000 : ℚ)]
          pairSlope := ![(10596697279821873/6409824218750000 : ℚ), (7220570225499593/3890000000000000 : ℚ), (28103356673423/13527832031250 : ℚ)]
          pairLower := ![(4405/6528 : ℚ), (98/131 : ℚ), (38459/48128 : ℚ)]
          pairUpper := ![(2243/2728 : ℚ), (71/83 : ℚ), (1375/1504 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1140645844653/2000000000000 : ℚ),(2851614611633/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(438860470109/625000000000 : ℚ),(1404353504349/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1728691813153/5000000000000 : ℚ),(3457383626307/10000000000000 : ℚ)⟩, ⟨(2283746582351/5000000000000 : ℚ),(4567493164703/10000000000000 : ℚ)⟩, ⟨(2728917910013/5000000000000 : ℚ),(5457835820027/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2947333326559/5000000000000 : ℚ),(5894666653119/10000000000000 : ℚ)⟩, ⟨(52477927973/80000000000 : ℚ),(3279870498313/5000000000000 : ℚ)⟩, ⟨(3924805428031/5000000000000 : ℚ),(7849610856063/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-15803838297301/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (152880764743377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-512680429661750857/656366000000000000 : ℚ), (-5535859061894347/5835000000000000 : ℚ), (-1576767308662333/1385250000000000 : ℚ)]
          pairSlope := ![(10639833902761239/6409824218750000 : ℚ), (5455612326032801/2917500000000000 : ℚ), (5681167963217/2705566406250 : ℚ)]
          pairLower := ![(4405/6528 : ℚ), (98/131 : ℚ), (38459/48128 : ℚ)]
          pairUpper := ![(2243/2728 : ℚ), (71/83 : ℚ), (1375/1504 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141105699083/250000000000 : ℚ),(5644227963321/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6949125670153/10000000000000 : ℚ),(3474562835077/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(105939002877/312500000000 : ℚ),(678009618413/2000000000000 : ℚ)⟩, ⟨(4501690624413/10000000000000 : ℚ),(2250845312207/5000000000000 : ℚ)⟩, ⟨(5396975865259/10000000000000 : ℚ),(269848793263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(291862635789/500000000000 : ℚ),(5837252715781/10000000000000 : ℚ)⟩, ⟨(6508721738561/10000000000000 : ℚ),(3254360869281/5000000000000 : ℚ)⟩, ⟨(7814494147479/10000000000000 : ℚ),(195362353687/250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 2 (5/16 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-22258962662571/40000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (267313490077851/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-776674934586549441/1912135000000000000 : ℚ), (-2068598274465541/3890000000000000 : ℚ), (-14347624014484249/21747500000000000 : ℚ)]
        pairSlope := ![(8362779469480491/7469277343750000 : ℚ), (321263557484111/243125000000000 : ℚ), (128157410833577/84951171875000 : ℚ)]
        pairLower := ![(2733/5456 : ℚ), (9/16 : ℚ), (465/752 : ℚ)]
        pairUpper := ![(4135/6016 : ℚ), (98/131 : ℚ), (38459/48128 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3273376862141/10000000000000 : ℚ),(1636688431071/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77347653379/156250000000 : ℚ),(4950249816257/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1546558061561/10000000000000 : ℚ),(773279030781/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(546216479607/2000000000000 : ℚ),(682770599509/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(3633730824893/10000000000000 : ℚ),(1816865412447/5000000000000 : ℚ)⟩, ⟨(2283746582351/5000000000000 : ℚ),(4567493164703/10000000000000 : ℚ)⟩, ⟨(2728917910013/5000000000000 : ℚ),(5457835820027/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-44889264387181/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (106676373123133/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-97380648986052779/239016875000000000 : ℚ), (-208506684528881/389000000000000 : ℚ), (-58073710543859897/86990000000000000 : ℚ)]
        pairSlope := ![(33211650801986437/29877109375000000 : ℚ), (80125224691063/60781250000000 : ℚ), (128345359187721/84951171875000 : ℚ)]
        pairLower := ![(2733/5456 : ℚ), (9/16 : ℚ), (465/752 : ℚ)]
        pairUpper := ![(4135/6016 : ℚ), (98/131 : ℚ), (38459/48128 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1603188013827/5000000000000 : ℚ),(641275205531/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4848926051051/10000000000000 : ℚ),(1212231512763/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1494013399591/10000000000000 : ℚ),(186751674949/1250000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(666555885529/2500000000000 : ℚ),(2666223542117/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1783122342211/5000000000000 : ℚ),(3566244684423/10000000000000 : ℚ)⟩, ⟨(4501690624413/10000000000000 : ℚ),(2250845312207/5000000000000 : ℚ)⟩, ⟨(5396975865259/10000000000000 : ℚ),(269848793263/500000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-146855802694897/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (318301345763649/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-504293607404902897/858560000000000000 : ℚ), (-2068598274465541/3890000000000000 : ℚ), (-32643173934420263/36650000000000000 : ℚ)]
        pairSlope := ![(18793373766953379/13415000000000000 : ℚ), (321263557484111/243125000000000 : ℚ), (129674254088451/71582031250000 : ℚ)]
        pairLower := ![(12983/21824 : ℚ), (9/16 : ℚ), (2147/3008 : ℚ)]
        pairUpper := ![(2293/3008 : ℚ), (98/131 : ℚ), (20841/24064 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2159644157277/5000000000000 : ℚ),(863857662911/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5894469365993/10000000000000 : ℚ),(2947234682997/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2460310392579/10000000000000 : ℚ),(123015519629/500000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(62866082743/156250000000 : ℚ),(4023429295553/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4805524564533/10000000000000 : ℚ),(2402762282267/5000000000000 : ℚ)⟩, ⟨(2283746582351/5000000000000 : ℚ),(4567493164703/10000000000000 : ℚ)⟩, ⟨(1356491195657/2000000000000 : ℚ),(3391227989143/5000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-59537227123693/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (127677911414097/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-509187924035883823/858560000000000000 : ℚ), (-208506684528881/389000000000000 : ℚ), (-16605260161767321/18325000000000000 : ℚ)]
        pairSlope := ![(18779703939356701/13415000000000000 : ℚ), (80125224691063/60781250000000 : ℚ), (130552117353709/71582031250000 : ℚ)]
        pairLower := ![(12983/21824 : ℚ), (9/16 : ℚ), (2147/3008 : ℚ)]
        pairUpper := ![(2293/3008 : ℚ), (98/131 : ℚ), (20841/24064 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2126329540131/5000000000000 : ℚ),(4252659080263/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5803541427913/10000000000000 : ℚ),(2901770713957/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1198621161007/5000000000000 : ℚ),(479448464403/2000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(3956162157621/10000000000000 : ℚ),(1978081078811/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(237037532207/500000000000 : ℚ),(4740750644141/10000000000000 : ℚ)⟩, ⟨(4501690624413/10000000000000 : ℚ),(2250845312207/5000000000000 : ℚ)⟩, ⟨(841733347771/1250000000000 : ℚ),(6733866782169/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.split 1 (15/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-155195490065779/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (329565711735009/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-118384939012072307/192985000000000000 : ℚ), (-13028981727134303/15990000000000000 : ℚ), (-29081917032490469/33150000000000000 : ℚ)]
          pairSlope := ![(17346805932013863/12061562500000000 : ℚ), (5457368820235453/3198000000000000 : ℚ), (58009436197403/32373046875000 : ℚ)]
          pairLower := ![(603/992 : ℚ), (161/227 : ℚ), (17233/24064 : ℚ)]
          pairUpper := ![(2947/3824 : ℚ), (107/131 : ℚ), (5137/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4564573237227/10000000000000 : ℚ),(1141143309307/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6103068735833/10000000000000 : ℚ),(3051534367917/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(325975710783/1250000000000 : ℚ),(521561137253/2000000000000 : ℚ)⟩, ⟨(3955123516707/10000000000000 : ℚ),(988780879177/2500000000000 : ℚ)⟩, ⟨(405958170439/1000000000000 : ℚ),(4059581704391/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4949121104271/10000000000000 : ℚ),(309320069017/625000000000 : ℚ)⟩, ⟨(5790335145397/10000000000000 : ℚ),(2895167572699/5000000000000 : ℚ)⟩, ⟨(408004271943/625000000000 : ℚ),(6528068351089/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-62982632819621/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (132331592215933/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-239253090411769383/385970000000000000 : ℚ), (-26464553033928589/31980000000000000 : ℚ), (-14788989735917881/16575000000000000 : ℚ)]
          pairSlope := ![(17347260357294297/12061562500000000 : ℚ), (54843237821380951/31980000000000000 : ℚ), (116764142472373/64746093750000 : ℚ)]
          pairLower := ![(603/992 : ℚ), (161/227 : ℚ), (17233/24064 : ℚ)]
          pairUpper := ![(2947/3824 : ℚ), (107/131 : ℚ), (5137/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2249379743557/5000000000000 : ℚ),(899751897423/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6015072373451/10000000000000 : ℚ),(1503768093363/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2543697774173/10000000000000 : ℚ),(1271848887087/5000000000000 : ℚ)⟩, ⟨(3887765413047/10000000000000 : ℚ),(485970676631/1250000000000 : ℚ)⟩, ⟨(1996185719489/5000000000000 : ℚ),(3992371438979/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2442537263203/5000000000000 : ℚ),(4885074526407/10000000000000 : ℚ)⟩, ⟨(573204149407/1000000000000 : ℚ),(5732041494071/10000000000000 : ℚ)⟩, ⟨(6476714895837/10000000000000 : ℚ),(3238357447919/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-149261614616779/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (12862985421339/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-361149272113441147/583690000000000000 : ℚ), (-3365540371177431/4805000000000000 : ℚ), (-7324675428224807/8725000000000000 : ℚ)]
          pairSlope := ![(26371758874816631/18240312500000000 : ℚ), (46728209362709/30031250000000 : ℚ), (118917619639107/68164062500000 : ℚ)]
          pairLower := ![(4667/7648 : ℚ), (21/32 : ℚ), (1053/1504 : ℚ)]
          pairUpper := ![(581/752 : ℚ), (179/227 : ℚ), (10169/12032 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4390047488727/10000000000000 : ℚ),(548755936091/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488771460803/2500000000000 : ℚ),(5955085843213/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2635255863783/10000000000000 : ℚ),(329406982973/1250000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(3819332287833/10000000000000 : ℚ),(1909666143917/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(498295984979/1000000000000 : ℚ),(4982959849791/10000000000000 : ℚ)⟩, ⟨(5265424249617/10000000000000 : ℚ),(2632712124809/5000000000000 : ℚ)⟩, ⟨(3174747203907/5000000000000 : ℚ),(1269898881563/2000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-12106157203999/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (129029723519873/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-364993699648572213/583690000000000000 : ℚ), (-3408760172881809/4805000000000000 : ℚ), (-7443736180355081/8725000000000000 : ℚ)]
          pairSlope := ![(6594120394186279/4560078125000000 : ℚ), (468339837247719/300312500000000 : ℚ), (59794627861793/34082031250000 : ℚ)]
          pairLower := ![(4667/7648 : ℚ), (21/32 : ℚ), (1053/1504 : ℚ)]
          pairUpper := ![(581/752 : ℚ), (179/227 : ℚ), (10169/12032 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864725514571/2000000000000 : ℚ),(540453446607/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5864987432721/10000000000000 : ℚ),(2932493716361/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1285485815307/5000000000000 : ℚ),(514194326123/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(3751858675389/10000000000000 : ℚ),(375185867539/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2459548023833/5000000000000 : ℚ),(4919096047667/10000000000000 : ℚ)⟩, ⟨(5203250419517/10000000000000 : ℚ),(2601625209759/5000000000000 : ℚ)⟩, ⟨(6296310924827/10000000000000 : ℚ),(1574077731207/2500000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-184194441838891/200000000000000 : ℚ)]
        slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (14684015529243/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-213357948896192753/271210000000000000 : ℚ), (-2474371237895973/3365000000000000 : ℚ), (-4032308286619641/3835000000000000 : ℚ)]
        pairSlope := ![(1774872748898931/1059414062500000 : ℚ), (6768566482199/4206250000000 : ℚ), (120145227138513/59921875000000 : ℚ)]
        pairLower := ![(2705/3968 : ℚ), (21/32 : ℚ), (4663/6016 : ℚ)]
        pairUpper := ![(311/376 : ℚ), (107/131 : ℚ), (2715/3008 : ℚ)]
        anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1083496716699/2000000000000 : ℚ),(677185447937/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1699538834403/2500000000000 : ℚ),(6798155337613/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(444240499827/1250000000000 : ℚ),(3553923998617/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(628312211173/1250000000000 : ℚ),(1005299537877/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2995131353391/5000000000000 : ℚ),(5990262706783/10000000000000 : ℚ)⟩, ⟨(5790335145397/10000000000000 : ℚ),(2895167572699/5000000000000 : ℚ)⟩, ⟨(7582779117863/10000000000000 : ℚ),(947847389733/1250000000000 : ℚ)⟩] }
      { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-599909794599/640000000000 : ℚ)]
        slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (147871368041243/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-108283842532569711/135605000000000000 : ℚ), (-5017214523170217/6730000000000000 : ℚ), (-1645873256690151/1534000000000000 : ℚ)]
        pairSlope := ![(1782784614718729/1059414062500000 : ℚ), (271637634761/168250000000 : ℚ), (60656970674533/29960937500000 : ℚ)]
        pairLower := ![(2705/3968 : ℚ), (21/32 : ℚ), (4663/6016 : ℚ)]
        pairUpper := ![(311/376 : ℚ), (107/131 : ℚ), (2715/3008 : ℚ)]
        anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214253498071/400000000000 : ℚ),(20923193171/39062500000 : ℚ)⟩]
        anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(840178227507/1250000000000 : ℚ),(6721425820057/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3486485925807/10000000000000 : ℚ),(217905370363/625000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(620359417697/1250000000000 : ℚ),(4962875341577/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5933685122401/10000000000000 : ℚ),(2966842561201/5000000000000 : ℚ)⟩, ⟨(573204149407/1000000000000 : ℚ),(5732041494071/10000000000000 : ℚ)⟩, ⟨(3772011514927/5000000000000 : ℚ),(1508804605971/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11111Data) reserveBounds (by decide +kernel)

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell11110Proof cell11111Proof

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![0,1,1/2,3/4] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,1/2,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1,1/2,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1,1/2,3/4] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part009
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![0,1,1/2,3/4] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  exact HlawkaHalfMinSixRelativeFace0Part009.checkedPacket

#print axioms solution
