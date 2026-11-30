-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_021_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:47:43.355279+00:00
-- url     : https://prove2.me/submissions/ffc2026c-bed7-4b94-80eb-c093b074c202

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
namespace HlawkaHalfFarEta12CoverPart055
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (1/8 : ℚ)) 0 (7/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (5/16 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (15/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (15/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (1/2 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.cell
      { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-17956268362033/200000000000000 : ℚ)]
        slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (84760056490041/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-5850067880701/282500000000000 : ℚ), (-2027079535623/24381250000000 : ℚ), (-476781304124543/745000000000000 : ℚ)]
        pairSlope := ![(1375936873101/7062500000000 : ℚ), (254244751760241/609531250000000 : ℚ), (4405251555803/2910156250000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (23/86 : ℚ), (9/16 : ℚ)]
        pairUpper := ![(197/672 : ℚ), (279/704 : ℚ), (437/512 : ℚ)]
        anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264062770029/5000000000000 : ℚ),(528125540059/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1569630675741/10000000000000 : ℚ),(784815337871/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(91012654659/2500000000000 : ℚ),(364050618637/10000000000000 : ℚ)⟩, ⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩] }
      { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-280073605351/3200000000000 : ℚ)]
        slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (32701460028149/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-4457900909323/226000000000000 : ℚ), (-632005078830079/7802000000000000 : ℚ), (-482480530364791/745000000000000 : ℚ)]
        pairSlope := ![(6500318469897/35312500000000 : ℚ), (245245441342099/609531250000000 : ℚ), (882759564979/582031250000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (23/86 : ℚ), (9/16 : ℚ)]
        pairUpper := ![(197/672 : ℚ), (279/704 : ℚ), (437/512 : ℚ)]
        anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(800210301/16000000000 : ℚ),(250065719063/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1486430001279/10000000000000 : ℚ),(2322546877/15625000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(342386490977/10000000000000 : ℚ),(171193245489/5000000000000 : ℚ)⟩, ⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-30939352015651/200000000000000 : ℚ)]
        slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (119390466826467/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-64338559212989/1070000000000000 : ℚ), (-49649931607547/338000000000000 : ℚ), (-48927631268331/67000000000000 : ℚ)]
        pairSlope := ![(2343109823103/6687500000000 : ℚ), (31115863099277/52812500000000 : ℚ), (4263944160061/2617187500000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (119/344 : ℚ), (39/64 : ℚ)]
        pairUpper := ![(127/336 : ℚ), (15/32 : ℚ), (223/256 : ℚ)]
        anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181996188327/2000000000000 : ℚ),(227495235409/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110546728543/500000000000 : ℚ),(2210934570861/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(361513068951/5000000000000 : ℚ),(723026137903/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩] }
      { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-12186616727751/80000000000000 : ℚ)]
        slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (46528750676617/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-498891191311/8560000000000 : ℚ), (-122175150450961/845000000000000 : ℚ), (-99241446493949/134000000000000 : ℚ)]
        pairSlope := ![(562418912391/1671875000000 : ℚ), (30314409645647/52812500000000 : ℚ), (171231636931/104687500000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (119/344 : ℚ), (39/64 : ℚ)]
        pairUpper := ![(127/336 : ℚ), (15/32 : ℚ), (223/256 : ℚ)]
        anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(870472623409/10000000000000 : ℚ),(87047262341/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2114943212573/10000000000000 : ℚ),(1057471606287/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(344347729807/5000000000000 : ℚ),(137739091923/2000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩] }
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/4 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 1 (1/4 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 0 (29/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-26495320393983/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (108285201193887/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-88871496830757/2270000000000000 : ℚ), (-1480084740858657/15893750000000000 : ℚ), (-3617304025219549/3165000000000000 : ℚ)]
            pairSlope := ![(4717586913737/17734375000000 : ℚ), (878735079341119/1986718750000000 : ℚ), (326380856639/154541015625 : ℚ)]
            pairLower := ![(31/164 : ℚ), (101/346 : ℚ), (257/320 : ℚ)]
            pairUpper := ![(1673/5248 : ℚ), (279/704 : ℚ), (949/1024 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(779274129233/10000000000000 : ℚ),(389637064617/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200528150359/1000000000000 : ℚ),(2005281503591/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2783160117/250000000000 : ℚ),(111326404681/10000000000000 : ℚ)⟩, ⟨(575814007/16000000000 : ℚ),(44985469297/1250000000000 : ℚ)⟩, ⟨(5532411705461/10000000000000 : ℚ),(2766205852731/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(456515691051/10000000000000 : ℚ),(114128922763/2500000000000 : ℚ)⟩, ⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(8143458558573/10000000000000 : ℚ),(4071729279287/5000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-10406244837657/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (42079810397801/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8544633994509/227000000000000 : ℚ), (-11556812880092303/127150000000000000 : ℚ), (-2464566516124999/2110000000000000 : ℚ)]
            pairSlope := ![(224627477319/886718750000 : ℚ), (848915653668687/1986718750000000 : ℚ), (440075220707/206054687500 : ℚ)]
            pairLower := ![(31/164 : ℚ), (101/346 : ℚ), (257/320 : ℚ)]
            pairUpper := ![(1673/5248 : ℚ), (279/704 : ℚ), (949/1024 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5807056271/78125000000 : ℚ),(743303202689/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382543730889/2000000000000 : ℚ),(956359327223/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(102429269609/10000000000000 : ℚ),(10242926961/1000000000000 : ℚ)⟩, ⟨(169197721593/5000000000000 : ℚ),(338395443187/10000000000000 : ℚ)⟩, ⟨(2736047627889/5000000000000 : ℚ),(5472095255779/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(431152407149/10000000000000 : ℚ),(8623048143/200000000000 : ℚ)⟩, ⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(405627329001/500000000000 : ℚ),(8112546580021/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-31692788203707/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (24242577558921/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9471640617851/172000000000000 : ℚ), (-1480084740858657/15893750000000000 : ℚ), (-208028563531/140625000000 : ℚ)]
            pairSlope := ![(3504221309507/10750000000000 : ℚ), (878735079341119/1986718750000000 : ℚ), (348653563531/140625000000 : ℚ)]
            pairLower := ![(145/656 : ℚ), (101/346 : ℚ), (577/640 : ℚ)]
            pairUpper := ![(231/656 : ℚ), (279/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(932140829519/10000000000000 : ℚ),(11651760369/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2244683107307/10000000000000 : ℚ),(561170776827/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(169845185119/10000000000000 : ℚ),(1061532407/62500000000 : ℚ)⟩, ⟨(575814007/16000000000 : ℚ),(44985469297/1250000000000 : ℚ)⟩, ⟨(3779712527641/5000000000000 : ℚ),(7559425055283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(298594623627/5000000000000 : ℚ),(119437849451/2000000000000 : ℚ)⟩, ⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-12488948986133/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (47260035519917/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45807164588819/860000000000000 : ℚ), (-11556812880092303/127150000000000000 : ℚ), (-186908283151/123046875000 : ℚ)]
            pairSlope := ![(16782299946581/53750000000000 : ℚ), (848915653668687/1986718750000000 : ℚ), (309955158151/123046875000 : ℚ)]
            pairLower := ![(145/656 : ℚ), (101/346 : ℚ), (577/640 : ℚ)]
            pairUpper := ![(231/656 : ℚ), (279/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446033892361/5000000000000 : ℚ),(892067784723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2148183432723/10000000000000 : ℚ),(537045858181/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15749850939/1000000000000 : ℚ),(157498509391/10000000000000 : ℚ)⟩, ⟨(169197721593/5000000000000 : ℚ),(338395443187/10000000000000 : ℚ)⟩, ⟨(7520358734791/10000000000000 : ℚ),(940044841849/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(566822898331/10000000000000 : ℚ),(141705724583/2500000000000 : ℚ)⟩, ⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-23688718506593/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (100914070593861/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1018785741461031/26930000000000000 : ℚ), (-85060894382297/1048250000000000 : ℚ), (-17967124418197/16000000000000 : ℚ)]
            pairSlope := ![(2186840776817/8415625000000 : ℚ), (33260819194867/81894531250000 : ℚ), (2611197926363/1250000000000 : ℚ)]
            pairLower := ![(3/16 : ℚ), (8/29 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(6701/21376 : ℚ), (533/1408 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348363507449/5000000000000 : ℚ),(696727014899/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1868779085071/10000000000000 : ℚ),(116798692817/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(61787178859/2000000000000 : ℚ),(38616986787/1250000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(436290320907/10000000000000 : ℚ),(109072580227/2500000000000 : ℚ)⟩, ⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-9284658192177/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (39134147721317/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-244712593864379/6732500000000000 : ℚ), (-165626768286979/2096500000000000 : ℚ), (-91781567052513/80000000000000 : ℚ)]
            pairSlope := ![(52025750617107/210390625000000 : ℚ), (128209457074017/327578125000000 : ℚ), (2639761554531/1250000000000 : ℚ)]
            pairLower := ![(3/16 : ℚ), (8/29 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(6701/21376 : ℚ), (533/1408 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165797467717/2500000000000 : ℚ),(663189870869/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1778824896423/10000000000000 : ℚ),(222353112053/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(289669633603/10000000000000 : ℚ),(72417408401/2500000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12865784087/312500000000 : ℚ),(82341018157/2000000000000 : ℚ)⟩, ⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-28444299110807/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (113234328595269/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-356367187502603/6750000000000000 : ℚ), (-85060894382297/1048250000000000 : ℚ), (-46734014361/31738281250 : ℚ)]
            pairSlope := ![(66834087002429/210937500000000 : ℚ), (33260819194867/81894531250000 : ℚ), (78472295611/31738281250 : ℚ)]
            pairLower := ![(7/32 : ℚ), (8/29 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(461/1336 : ℚ), (533/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(836597032669/10000000000000 : ℚ),(83659703267/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2096932011023/10000000000000 : ℚ),(131058250689/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(61787178859/2000000000000 : ℚ),(38616986787/1250000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(282673480237/5000000000000 : ℚ),(22613878419/400000000000 : ℚ)⟩, ⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-11186415696621/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (44060926879959/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-114803076959143/2250000000000000 : ℚ), (-165626768286979/2096500000000000 : ℚ), (-307096713647/203125000000 : ℚ)]
            pairSlope := ![(10660086928787/35156250000000 : ℚ), (128209457074017/327578125000000 : ℚ), (510221713647/203125000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (8/29 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(461/1336 : ℚ), (533/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(399514846307/5000000000000 : ℚ),(159805938523/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1001384701817/5000000000000 : ℚ),(400553880727/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(289669633603/10000000000000 : ℚ),(72417408401/2500000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(418793387/7812500000 : ℚ),(536055535361/10000000000000 : ℚ)⟩, ⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (29/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-41244574512599/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (143081157320001/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-287299338364019/3270000000000000 : ℚ), (-44478054415793/279500000000000 : ℚ), (-21346090660721/17812500000000 : ℚ)]
            pairSlope := ![(10996759452011/25546875000000 : ℚ), (13435442661229/21835937500000 : ℚ), (2420112184697/1113281250000 : ℚ)]
            pairLower := ![(181/656 : ℚ), (509/1384 : ℚ), (211/256 : ℚ)]
            pairUpper := ![(1051/2624 : ℚ), (15/32 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1213075720957/10000000000000 : ℚ),(606537860479/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2649651061481/10000000000000 : ℚ),(1324825530741/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(154547430953/5000000000000 : ℚ),(309094861907/10000000000000 : ℚ)⟩, ⟨(134307592599/2000000000000 : ℚ),(167884490749/2500000000000 : ℚ)⟩, ⟨(1186710318593/2000000000000 : ℚ),(2966775796483/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105690269031/1250000000000 : ℚ),(845522152249/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-3266486768207/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (11211825305439/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-140090841802991/1635000000000000 : ℚ), (-876720494289677/5590000000000000 : ℚ), (-698691116875517/570000000000000 : ℚ)]
            pairSlope := ![(21233543076263/51093750000000 : ℚ), (52418199252373/87343750000000 : ℚ), (2449407954583/1113281250000 : ℚ)]
            pairLower := ![(181/656 : ℚ), (509/1384 : ℚ), (211/256 : ℚ)]
            pairUpper := ![(1051/2624 : ℚ), (15/32 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(233320483443/2000000000000 : ℚ),(18228162769/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(318517764359/1250000000000 : ℚ),(2548142114873/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(289821448449/10000000000000 : ℚ),(5796428969/200000000000 : ℚ)⟩, ⟨(159694390901/2500000000000 : ℚ),(127755512721/2000000000000 : ℚ)⟩, ⟨(1469118596309/2500000000000 : ℚ),(5876474385237/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(50482046437/625000000000 : ℚ),(807712742993/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-47249513259089/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (31173086090457/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-308682092239/2800000000000 : ℚ), (-44478054415793/279500000000000 : ℚ), (-165064695377/109863281250 : ℚ)]
            pairSlope := ![(540874137043/1093750000000 : ℚ), (13435442661229/21835937500000 : ℚ), (274927976627/109863281250 : ℚ)]
            pairLower := ![(799/2624 : ℚ), (509/1384 : ℚ), (467/512 : ℚ)]
            pairUpper := ![(141/328 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(694845783221/5000000000000 : ℚ),(1389691566443/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2886396860227/10000000000000 : ℚ),(721599215057/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80668495437/2000000000000 : ℚ),(201671238593/5000000000000 : ℚ)⟩, ⟨(134307592599/2000000000000 : ℚ),(167884490749/2500000000000 : ℚ)⟩, ⟨(7800576186983/10000000000000 : ℚ),(975072023373/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(511684463483/5000000000000 : ℚ),(1023368926967/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-18757483648943/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (61221905574621/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7556710723941/70000000000000 : ℚ), (-876720494289677/5590000000000000 : ℚ), (-678158005607/439453125000 : ℚ)]
            pairSlope := ![(24641329231927/51406250000000 : ℚ), (52418199252373/87343750000000 : ℚ), (1117611130607/439453125000 : ℚ)]
            pairLower := ![(799/2624 : ℚ), (509/1384 : ℚ), (467/512 : ℚ)]
            pairUpper := ![(141/328 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1339820260637/10000000000000 : ℚ),(669910130319/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556562777951/2000000000000 : ℚ),(695703472439/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(380060826693/10000000000000 : ℚ),(190030413347/5000000000000 : ℚ)⟩, ⟨(159694390901/2500000000000 : ℚ),(127755512721/2000000000000 : ℚ)⟩, ⟨(1552955547757/2000000000000 : ℚ),(3882388869393/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(49053442837/500000000000 : ℚ),(981068856741/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-37927348288207/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (135723450422727/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7793591765818821/90760000000000000 : ℚ), (-266600824273887/1850000000000000 : ℚ), (-5953765712395437/5045000000000000 : ℚ)]
            pairSlope := ![(4808592161513/11345000000000 : ℚ), (16719100351243/28906250000000 : ℚ), (16973373373873/7882812500000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (41/116 : ℚ), (1467/1792 : ℚ)]
            pairUpper := ![(4231/10688 : ℚ), (29/64 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1115510243769/10000000000000 : ℚ),(111551024377/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50267944601/200000000000 : ℚ),(2513397230051/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152497655689/5000000000000 : ℚ),(304995311379/10000000000000 : ℚ)⟩, ⟨(75403213571/1250000000000 : ℚ),(603225708569/10000000000000 : ℚ)⟩, ⟨(2912853866899/5000000000000 : ℚ),(5825707733799/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(819173258503/10000000000000 : ℚ),(102396657313/1250000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8250475358637/10000000000000 : ℚ),(4125237679319/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-14995543810671/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (53093876400653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1519414759495583/18152000000000000 : ℚ), (-262274626414901/1850000000000000 : ℚ), (-95127627078011/78828125000000 : ℚ)]
            pairSlope := ![(580030477967171/1418125000000000 : ℚ), (16277865883799/28906250000000 : ℚ), (686962118969/315312500000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (41/116 : ℚ), (1467/1792 : ℚ)]
            pairUpper := ![(4231/10688 : ℚ), (29/64 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1071110272189/10000000000000 : ℚ),(107111027219/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2413358018211/10000000000000 : ℚ),(603339504553/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(142953410939/5000000000000 : ℚ),(285906821879/10000000000000 : ℚ)⟩, ⟨(57265905941/1000000000000 : ℚ),(572659059411/10000000000000 : ℚ)⟩, ⟨(45060222179/78125000000 : ℚ),(5767708438913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(782083449737/10000000000000 : ℚ),(391041724869/5000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8221144578087/10000000000000 : ℚ),(1027643072261/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-43515655386901/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (147992396948271/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-129449651131193/1209000000000000 : ℚ), (-266600824273887/1850000000000000 : ℚ), (-9498135513753/6347656250000 : ℚ)]
            pairSlope := ![(5725793482339/11806640625000 : ℚ), (16719100351243/28906250000000 : ℚ), (15845791763753/6347656250000 : ℚ)]
            pairLower := ![(271/896 : ℚ), (41/116 : ℚ), (3259/3584 : ℚ)]
            pairUpper := ![(283/668 : ℚ), (29/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63993610863/500000000000 : ℚ),(1279872217261/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1370299971743/5000000000000 : ℚ),(2740599943487/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(396082321933/10000000000000 : ℚ),(198041160967/5000000000000 : ℚ)⟩, ⟨(75403213571/1250000000000 : ℚ),(603225708569/10000000000000 : ℚ)⟩, ⟨(96703943279/125000000000 : ℚ),(7736315462321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(983845553653/10000000000000 : ℚ),(491922776827/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-3449774371377/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (58040931473459/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2111460810622181/20150000000000000 : ℚ), (-262274626414901/1850000000000000 : ℚ), (-487745864811/317382812500 : ℚ)]
            pairSlope := ![(36979187594181/78710937500000 : ℚ), (16277865883799/28906250000000 : ℚ), (805128677311/317382812500 : ℚ)]
            pairLower := ![(271/896 : ℚ), (41/116 : ℚ), (3259/3584 : ℚ)]
            pairUpper := ![(283/668 : ℚ), (29/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123206227549/1000000000000 : ℚ),(1232062275491/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659556039471/2500000000000 : ℚ),(527644831577/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(186547111013/5000000000000 : ℚ),(373094222027/10000000000000 : ℚ)⟩, ⟨(57265905941/1000000000000 : ℚ),(572659059411/10000000000000 : ℚ)⟩, ⟨(7699632350539/10000000000000 : ℚ),(384981617527/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(235622866177/2500000000000 : ℚ),(942491464709/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 0 (29/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-25506751464789/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (21144692996847/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1084347626656489/25180000000000000 : ℚ), (-335404394186733/4010000000000000 : ℚ), (-2953634752577921/2730000000000000 : ℚ)]
            pairSlope := ![(444593095862153/1573750000000000 : ℚ), (12963588724693/31328125000000 : ℚ), (1361083117561/666503906250 : ℚ)]
            pairLower := ![(523/2672 : ℚ), (19/68 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(37/112 : ℚ), (263/688 : ℚ), (1873/2048 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187549643123/2500000000000 : ℚ),(750198572493/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244730243019/1250000000000 : ℚ),(1957841944153/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4892784929/400000000000 : ℚ),(61159811613/5000000000000 : ℚ)⟩, ⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(74540403217/1000000000000 : ℚ),(745404032171/10000000000000 : ℚ)⟩, ⟨(30691715399/39062500000 : ℚ),(1571415828429/2000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-400436992271/3200000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (41055395437221/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1044401949591251/25180000000000000 : ℚ), (-980165932904387/12030000000000000 : ℚ), (-1507798273864241/1365000000000000 : ℚ)]
            pairSlope := ![(424135986862259/1573750000000000 : ℚ), (149992436807819/375937500000000 : ℚ), (1375072284191/666503906250 : ℚ)]
            pairLower := ![(523/2672 : ℚ), (19/68 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(37/112 : ℚ), (263/688 : ℚ), (1873/2048 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5720528461/80000000000 : ℚ),(357533028813/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373230867611/2000000000000 : ℚ),(233269292257/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(112740354589/10000000000000 : ℚ),(11274035459/1000000000000 : ℚ)⟩, ⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(88801462057/1250000000000 : ℚ),(710411696457/10000000000000 : ℚ)⟩, ⟨(7822066772347/10000000000000 : ℚ),(1955516693087/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-31320884949979/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (120315352985361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9603226002497/155000000000000 : ℚ), (-335404394186733/4010000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(839816875518159/2392812500000000 : ℚ), (12963588724693/31328125000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(1235/5344 : ℚ), (19/68 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(247/672 : ℚ), (263/688 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(921202498527/10000000000000 : ℚ),(28787578079/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2228062092321/10000000000000 : ℚ),(1114031046161/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9577041653/500000000000 : ℚ),(191540833061/10000000000000 : ℚ)⟩, ⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(74540403217/1000000000000 : ℚ),(745404032171/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-12339698079377/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (46899840033299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-37235701766679/620000000000000 : ℚ), (-980165932904387/12030000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(1612301486150523/4785625000000000 : ℚ), (149992436807819/375937500000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(1235/5344 : ℚ), (19/68 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(247/672 : ℚ), (263/688 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220351751417/2500000000000 : ℚ),(881407005669/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532952727651/2500000000000 : ℚ),(426362182121/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89006434021/5000000000000 : ℚ),(178012868043/10000000000000 : ℚ)⟩, ⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(88801462057/1250000000000 : ℚ),(710411696457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-23028653721391/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (99134374131747/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-114818873888699/2834000000000000 : ℚ), (-39905470765171/533125000000000 : ℚ), (-722226147213859/670000000000000 : ℚ)]
            pairSlope := ![(6012159948537/22140625000000 : ℚ), (102925603506557/266562500000000 : ℚ), (2665663279961/1308593750000 : ℚ)]
            pairLower := ![(261/1360 : ℚ), (23/86 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(701/2176 : ℚ), (509/1384 : ℚ), (467/512 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135462668949/2000000000000 : ℚ),(338656672373/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91791087159/500000000000 : ℚ),(1835821743181/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14497206671/1250000000000 : ℚ),(115977653369/10000000000000 : ℚ)⟩, ⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(469634120929/10000000000000 : ℚ),(46963412093/1000000000000 : ℚ)⟩, ⟨(134307592599/2000000000000 : ℚ),(167884490749/2500000000000 : ℚ)⟩, ⟨(7800576186983/10000000000000 : ℚ),(975072023373/1250000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-9021227273013/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (7684774742557/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-138075944169583/3542500000000000 : ℚ), (-4344852808829669/59710000000000000 : ℚ), (-368661713131139/335000000000000 : ℚ)]
            pairSlope := ![(5728745914107/22140625000000 : ℚ), (693274017638957/1865937500000000 : ℚ), (134642776741/65429687500 : ℚ)]
            pairLower := ![(261/1360 : ℚ), (23/86 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(701/2176 : ℚ), (509/1384 : ℚ), (467/512 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322186688321/5000000000000 : ℚ),(644373376643/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1746539714217/10000000000000 : ℚ),(873269857109/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(106789707547/10000000000000 : ℚ),(26697426887/2500000000000 : ℚ)⟩, ⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(221887380659/5000000000000 : ℚ),(443774761319/10000000000000 : ℚ)⟩, ⟨(159694390901/2500000000000 : ℚ),(127755512721/2000000000000 : ℚ)⟩, ⟨(1552955547757/2000000000000 : ℚ),(3882388869393/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-28195902908707/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (112610712157947/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25648336099199/446250000000000 : ℚ), (-39905470765171/533125000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(438960769027/1312500000000 : ℚ), (102925603506557/266562500000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(613/2720 : ℚ), (23/86 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(97/272 : ℚ), (509/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(829291262019/10000000000000 : ℚ),(41464563101/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26067294481/125000000000 : ℚ),(2085383558481/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89490563893/5000000000000 : ℚ),(178981127787/10000000000000 : ℚ)⟩, ⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(134307592599/2000000000000 : ℚ),(167884490749/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-11086926853797/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (43811153032911/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1324113109451/23800000000000 : ℚ), (-4344852808829669/59710000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(140253338251/437500000000 : ℚ), (693274017638957/1865937500000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(613/2720 : ℚ), (23/86 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(97/272 : ℚ), (509/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395961673349/5000000000000 : ℚ),(791923346699/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39828320939/200000000000 : ℚ),(1991416046951/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(83065717963/5000000000000 : ℚ),(166131435927/10000000000000 : ℚ)⟩, ⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(159694390901/2500000000000 : ℚ),(127755512721/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (29/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-40082792043553/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (140530132913337/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-392104499580661/4190000000000000 : ℚ), (-1718626649367461/11670000000000000 : ℚ), (-468445101665143/410000000000000 : ℚ)]
            pairSlope := ![(337408737035839/752890625000000 : ℚ), (427587652888039/729375000000000 : ℚ), (211306876959/100097656250 : ℚ)]
            pairLower := ![(3013/10688 : ℚ), (97/272 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (157/344 : ℚ), (947/1024 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(589452824169/5000000000000 : ℚ),(1178905648339/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520481973753/2000000000000 : ℚ),(1301204934383/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(163774867973/5000000000000 : ℚ),(327549735947/10000000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(601438563241/5000000000000 : ℚ),(1202877126483/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-15863983581639/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (55030510999541/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-382843268196763/4190000000000000 : ℚ), (-563803040666157/3890000000000000 : ℚ), (-5984255647823/5125000000000 : ℚ)]
            pairSlope := ![(14179956108773/32734375000000 : ℚ), (138822318089397/243125000000000 : ℚ), (854731492043/400390625000 : ℚ)]
            pairLower := ![(3013/10688 : ℚ), (97/272 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (157/344 : ℚ), (947/1024 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1133141684401/10000000000000 : ℚ),(566570842201/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(500277372723/2000000000000 : ℚ),(2442760609/9765625000 : ℚ)⟩]
            lowerPowers := ![⟨(1200998383/39062500000 : ℚ),(307455586049/10000000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(57830684317/500000000000 : ℚ),(1156613686341/10000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-46825057747839/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (154982361424131/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-34884893712180401/291715000000000000 : ℚ), (-1718626649367461/11670000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(1186573175201841/2279023437500000 : ℚ), (427587652888039/729375000000000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(6701/21376 : ℚ), (97/272 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(149/336 : ℚ), (157/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1377207580817/10000000000000 : ℚ),(688603790409/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(717510932519/2500000000000 : ℚ),(2870043730077/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(436290320907/10000000000000 : ℚ),(109072580227/2500000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(601438563241/5000000000000 : ℚ),(1202877126483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-3717174767661/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (60864875691323/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17105916297852887/145857500000000000 : ℚ), (-563803040666157/3890000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(2303851734907401/4558046875000000 : ℚ), (138822318089397/243125000000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(6701/21376 : ℚ), (97/272 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(149/336 : ℚ), (157/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66378120851/500000000000 : ℚ),(1327562417021/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(345823157337/1250000000000 : ℚ),(2766585258697/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12865784087/312500000000 : ℚ),(82341018157/2000000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(57830684317/500000000000 : ℚ),(1156613686341/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-37138314631673/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (133938734637177/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-122192669032693/1360000000000000 : ℚ), (-7911142682752329/58150000000000000 : ℚ), (-1719753663681619/1510000000000000 : ℚ)]
            pairSlope := ![(109107918583/250000000000 : ℚ), (1013668269088167/1817187500000000 : ℚ), (19879948339/9437500000 : ℚ)]
            pairLower := ![(303/1088 : ℚ), (119/344 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(439/1088 : ℚ), (307/692 : ℚ), (1181/1280 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(546151685759/5000000000000 : ℚ),(1092303371519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99213877509/400000000000 : ℚ),(1240173468863/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39619326857/1250000000000 : ℚ),(316954614857/10000000000000 : ℚ)⟩, ⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(862494207771/10000000000000 : ℚ),(215623551943/2500000000000 : ℚ)⟩, ⟨(139282698319/1250000000000 : ℚ),(1114261586553/10000000000000 : ℚ)⟩, ⟨(1609302926971/2000000000000 : ℚ),(1005814329357/1250000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-14677863749483/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (52375315827197/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-23842770311331/272000000000000 : ℚ), (-3796133836741/28393554687500 : ℚ), (-439359906765097/377500000000000 : ℚ)]
            pairSlope := ![(526899807697/1250000000000 : ℚ), (1971733316322943/3634375000000000 : ℚ), (251277119701/117968750000 : ℚ)]
            pairLower := ![(303/1088 : ℚ), (119/344 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(439/1088 : ℚ), (307/692 : ℚ), (1181/1280 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1048418839247/10000000000000 : ℚ),(65526177453/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2380696173963/10000000000000 : ℚ),(595174043491/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11893173581/400000000000 : ℚ),(148664669763/5000000000000 : ℚ)⟩, ⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(412114573611/5000000000000 : ℚ),(824229147223/10000000000000 : ℚ)⟩, ⟨(1069889124251/10000000000000 : ℚ),(267472281063/2500000000000 : ℚ)⟩, ⟨(8014193090121/10000000000000 : ℚ),(4007096545061/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-43227571623797/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (147374762466681/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-103292587918473/910000000000000 : ℚ), (-7911142682752329/58150000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(1789546870031/3554687500000 : ℚ), (1013668269088167/1817187500000000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(671/2176 : ℚ), (119/344 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(59/136 : ℚ), (307/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(317849791351/2500000000000 : ℚ),(254279833081/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2729162267901/10000000000000 : ℚ),(1364581133951/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(208661249181/5000000000000 : ℚ),(417322498363/10000000000000 : ℚ)⟩, ⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(139282698319/1250000000000 : ℚ),(1114261586553/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-17132572798681/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (57791593204829/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-75899796753751/682500000000000 : ℚ), (-3796133836741/28393554687500 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(10413318336361/21328125000000 : ℚ), (1971733316322943/3634375000000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(671/2176 : ℚ), (119/344 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(59/136 : ℚ), (307/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38242349997/312500000000 : ℚ),(244751039981/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2626890600219/10000000000000 : ℚ),(131344530011/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(196741049821/5000000000000 : ℚ),(393482099643/10000000000000 : ℚ)⟩, ⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(1069889124251/10000000000000 : ℚ),(267472281063/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/2 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.cell
      { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-15396166830419/200000000000000 : ℚ)]
        slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (76936032715077/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3570703819131/160625000000000 : ℚ), (-27071585385467/395000000000000 : ℚ), (-6701811436643/15000000000000 : ℚ)]
        pairSlope := ![(207806367571/1003906250000 : ℚ), (9106599642357/24687500000000 : ℚ), (292118312143/234375000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (1/4 : ℚ), (29/64 : ℚ)]
        pairUpper := ![(433/1408 : ℚ), (247/672 : ℚ), (103/128 : ℚ)]
        anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452828436187/10000000000000 : ℚ),(113207109047/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56989653863/400000000000 : ℚ),(89046334161/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(414276360451/10000000000000 : ℚ),(103569090113/2500000000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩] }
      { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-5986481023891/80000000000000 : ℚ)]
        slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (29598424319387/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-54515055597859/2570000000000000 : ℚ), (-52562356494889/790000000000000 : ℚ), (-20228409750767/45000000000000 : ℚ)]
        pairSlope := ![(1967402102083/10039062500000 : ℚ), (8752381894431/24687500000000 : ℚ), (436745711357/351562500000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (1/4 : ℚ), (29/64 : ℚ)]
        pairUpper := ![(433/1408 : ℚ), (247/672 : ℚ), (103/128 : ℚ)]
        anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(427605787419/10000000000000 : ℚ),(21380289371/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168172865451/1250000000000 : ℚ),(1345382923609/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(195278494663/5000000000000 : ℚ),(390556989327/10000000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩] }
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-24924323858921/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (20839394090277/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1152085063609/21250000000000 : ℚ), (-48647463763087/380000000000000 : ℚ), (-137203129029259/295000000000000 : ℚ)]
          pairSlope := ![(214716230403/664062500000 : ℚ), (12817139518491/23750000000000 : ℚ), (354068693449/288085937500 : ℚ)]
          pairLower := ![(7/32 : ℚ), (37/112 : ℚ), (131/256 : ℚ)]
          pairUpper := ![(45/128 : ℚ), (149/336 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73306834879/1000000000000 : ℚ),(733068348791/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1929573526877/10000000000000 : ℚ),(964786763439/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(594575307493/10000000000000 : ℚ),(297287653747/5000000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-9778149233871/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (40445310119357/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8912660884649/170000000000000 : ℚ), (-47760021660759/380000000000000 : ℚ), (-137997239436901/295000000000000 : ℚ)]
          pairSlope := ![(411237631713/1328125000000 : ℚ), (12454569485967/23750000000000 : ℚ), (1410182850661/1152343750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (37/112 : ℚ), (131/256 : ℚ)]
          pairUpper := ![(45/128 : ℚ), (149/336 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(698439230989/10000000000000 : ℚ),(69843923099/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1838423187243/10000000000000 : ℚ),(459605796811/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(564296031907/10000000000000 : ℚ),(141074007977/2500000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-30660674494871/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (118712244121263/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-48127885676029/642500000000000 : ℚ), (-48647463763087/380000000000000 : ℚ), (-712471552578717/995000000000000 : ℚ)]
          pairSlope := ![(3955999889533/10039062500000 : ℚ), (12817139518491/23750000000000 : ℚ), (309067249139/194335937500 : ℚ)]
          pairLower := ![(1379/5504 : ℚ), (37/112 : ℚ), (649/1024 : ℚ)]
          pairUpper := ![(25/64 : ℚ), (149/336 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180356908793/2000000000000 : ℚ),(450892271983/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1099187445567/5000000000000 : ℚ),(439674978227/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9529097309/400000000000 : ℚ),(119113716363/5000000000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(2919112270123/10000000000000 : ℚ),(729778067531/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-12074825821237/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (46256683064999/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-46812493848829/642500000000000 : ℚ), (-47760021660759/380000000000000 : ℚ), (-1444142850482409/1990000000000000 : ℚ)]
          pairSlope := ![(7620280644721/20078125000000 : ℚ), (12454569485967/23750000000000 : ℚ), (620015511153/388671875000 : ℚ)]
          pairLower := ![(1379/5504 : ℚ), (37/112 : ℚ), (649/1024 : ℚ)]
          pairUpper := ![(25/64 : ℚ), (149/336 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(431243779329/5000000000000 : ℚ),(862487558659/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1051288251477/5000000000000 : ℚ),(420515300591/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11114912981/500000000000 : ℚ),(222298259621/10000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(2853303935723/10000000000000 : ℚ),(713325983931/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 0 (29/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-24067982012797/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (101928346682157/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-220080367140971/4479375000000000 : ℚ), (-439279609507491/6310000000000000 : ℚ), (-24124750508429/25000000000000 : ℚ)]
            pairSlope := ![(86515264942249/279960937500000 : ℚ), (18329331942117/49296875000000 : ℚ), (372879328683/195312500000 : ℚ)]
            pairLower := ![(55/272 : ℚ), (83/328 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(991/2816 : ℚ), (247/672 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22121306997/312500000000 : ℚ),(141576364781/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377512395119/2000000000000 : ℚ),(471890493899/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(133549793471/10000000000000 : ℚ),(2086715523/156250000000 : ℚ)⟩, ⟨(122354930797/5000000000000 : ℚ),(48941972319/2000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(298099134549/5000000000000 : ℚ),(596198269099/10000000000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-9436083470419/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (39539108953311/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-566746913058181/11945000000000000 : ℚ), (-2132777216940719/31550000000000000 : ℚ), (-29498201053097/30000000000000 : ℚ)]
            pairSlope := ![(275870796861/933203125000 : ℚ), (352398831442497/985937500000000 : ℚ), (338396632649/175781250000 : ℚ)]
            pairLower := ![(55/272 : ℚ), (83/328 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(991/2816 : ℚ), (247/672 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674005962171/10000000000000 : ℚ),(168501490543/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35944644503/200000000000 : ℚ),(1797232225151/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(123291435741/10000000000000 : ℚ),(61645717871/5000000000000 : ℚ)⟩, ⟨(114230397527/5000000000000 : ℚ),(45692159011/2000000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(565864906641/10000000000000 : ℚ),(282932453321/5000000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-38379112425751/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (136739103725889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-105451936059987/1030000000000000 : ℚ), (-1967488601533407/15205000000000000 : ℚ), (-93140380698127/90000000000000 : ℚ)]
            pairSlope := ![(1915753009721/4023437500000 : ℚ), (32237931576501/59394531250000 : ℚ), (1574540411099/791015625000 : ℚ)]
            pairLower := ![(313/1088 : ℚ), (437/1312 : ℚ), (387/512 : ℚ)]
            pairUpper := ![(55/128 : ℚ), (149/336 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225759484857/2000000000000 : ℚ),(564398712143/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2532205624553/10000000000000 : ℚ),(1266102812277/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(172998245331/5000000000000 : ℚ),(345996490663/10000000000000 : ℚ)⟩, ⟨(513899890577/10000000000000 : ℚ),(256949945289/5000000000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-15177487975661/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (53502922099539/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19339494799819/193125000000000 : ℚ), (-965963883667973/7602500000000000 : ℚ), (-47511101460307/45000000000000 : ℚ)]
            pairSlope := ![(2226228382733/4828125000000 : ℚ), (25064603932389/47515625000000 : ℚ), (1589591255947/791015625000 : ℚ)]
            pairLower := ![(313/1088 : ℚ), (437/1312 : ℚ), (387/512 : ℚ)]
            pairUpper := ![(55/128 : ℚ), (149/336 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(542053141987/5000000000000 : ℚ),(43364251359/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607987751131/2500000000000 : ℚ),(97278040181/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(325100371673/10000000000000 : ℚ),(162550185837/5000000000000 : ℚ)⟩, ⟨(486413819647/10000000000000 : ℚ),(1900053983/39062500000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-30768202062653/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (118974205397601/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1352746379093451/18610000000000000 : ℚ), (-439279609507491/6310000000000000 : ℚ), (-238633440841/170898437500 : ℚ)]
            pairSlope := ![(2840514502749/7269531250000 : ℚ), (18329331942117/49296875000000 : ℚ), (409531878341/170898437500 : ℚ)]
            pairLower := ![(131/544 : ℚ), (83/328 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (247/672 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7069899371/78125000000 : ℚ),(904947119489/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2203226025881/10000000000000 : ℚ),(1101613012941/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6689066149/312500000000 : ℚ),(214050116769/10000000000000 : ℚ)⟩, ⟨(122354930797/5000000000000 : ℚ),(48941972319/2000000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-12117958060779/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (9272352575101/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1315417004545877/18610000000000000 : ℚ), (-2132777216940719/31550000000000000 : ℚ), (-244788849971/170898437500 : ℚ)]
            pairSlope := ![(109422427340677/290781250000000 : ℚ), (352398831442497/985937500000000 : ℚ), (415687287471/170898437500 : ℚ)]
            pairLower := ![(131/544 : ℚ), (83/328 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (247/672 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(865568432911/10000000000000 : ℚ),(54098027057/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2107352857977/10000000000000 : ℚ),(1053676428989/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(49835531861/2500000000000 : ℚ),(39868425489/2000000000000 : ℚ)⟩, ⟨(114230397527/5000000000000 : ℚ),(45692159011/2000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-46192889219261/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (153661634147943/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21362355159329/159500000000000 : ℚ), (-1967488601533407/15205000000000000 : ℚ), (-1743046501003/1220703125000 : ℚ)]
            pairSlope := ![(55977327201/99687500000 : ℚ), (32237931576501/59394531250000 : ℚ), (2963749626003/1220703125000 : ℚ)]
            pairLower := ![(701/2176 : ℚ), (437/1312 : ℚ), (899/1024 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (149/336 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(849133993/6250000000 : ℚ),(1358614388801/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1422792908777/5000000000000 : ℚ),(569117163511/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(469634120929/10000000000000 : ℚ),(46963412093/1000000000000 : ℚ)⟩, ⟨(513899890577/10000000000000 : ℚ),(256949945289/5000000000000 : ℚ)⟩, ⟨(1759062593499/2500000000000 : ℚ),(7036250373997/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-18330337933807/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (60331009818189/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1316402276633/10000000000000 : ℚ), (-965963883667973/7602500000000000 : ℚ), (-894349895317/610351562500 : ℚ)]
            pairSlope := ![(666971506/1220703125 : ℚ), (25064603932389/47515625000000 : ℚ), (1504701457817/610351562500 : ℚ)]
            pairLower := ![(701/2176 : ℚ), (437/1312 : ℚ), (899/1024 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (149/336 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1309309852413/10000000000000 : ℚ),(654654926207/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2742318628099/10000000000000 : ℚ),(27423186281/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(221887380659/5000000000000 : ℚ),(443774761319/10000000000000 : ℚ)⟩, ⟨(486413819647/10000000000000 : ℚ),(1900053983/39062500000 : ℚ)⟩, ⟨(1398119416873/2000000000000 : ℚ),(3495298542183/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-22060469637887/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (19297865816433/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3086221969313019/68962000000000000 : ℚ), (-9523734886053/145000000000000 : ℚ), (-1038298654019191/1055000000000000 : ℚ)]
            pairSlope := ![(195861313712383/673457031250000 : ℚ), (101232658063/283203125000 : ℚ), (3182139079649/1648437500000 : ℚ)]
            pairLower := ![(135/688 : ℚ), (1/4 : ℚ), (59/80 : ℚ)]
            pairUpper := ![(1907/5632 : ℚ), (97/272 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(648837342289/10000000000000 : ℚ),(64883734229/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1786839427447/10000000000000 : ℚ),(223354928431/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15392969353/1250000000000 : ℚ),(4925750193/400000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(107445374099/2000000000000 : ℚ),(16788339703/312500000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-8635080445849/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (7473787040093/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-371880011474593/8620250000000000 : ℚ), (-18474444341503/290000000000000 : ℚ), (-529159437781373/527500000000000 : ℚ)]
            pairSlope := ![(37404582739557/134691406250000 : ℚ), (6220649886503/18125000000000 : ℚ), (3209712269111/1648437500000 : ℚ)]
            pairLower := ![(135/688 : ℚ), (1/4 : ℚ), (59/80 : ℚ)]
            pairUpper := ![(1907/5632 : ℚ), (97/272 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9637366569/156250000000 : ℚ),(616791460417/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1698587963657/10000000000000 : ℚ),(849293981829/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(113514060279/10000000000000 : ℚ),(2837851507/250000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(63613917603/1250000000000 : ℚ),(20356453633/400000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-35974275875129/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (131279928592419/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-143493794952059/1493000000000000 : ℚ), (-244595623211371/1970000000000000 : ℚ), (-5262971353257/5000000000000 : ℚ)]
            pairSlope := ![(6661716400417/14580078125000 : ℚ), (32504165432151/61562500000000 : ℚ), (31404616603/15625000000 : ℚ)]
            pairLower := ![(777/2752 : ℚ), (37/112 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(107/256 : ℚ), (59/136 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529033468751/5000000000000 : ℚ),(1058066937503/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607777447187/2500000000000 : ℚ),(2431109788749/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13156670017/400000000000 : ℚ),(164458375213/5000000000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(948611299301/10000000000000 : ℚ),(474305649651/5000000000000 : ℚ)⟩, ⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-14209428400871/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (10261070631669/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1401835043559467/14930000000000000 : ℚ), (-119990292666389/985000000000000 : ℚ), (-40818439246177/38000000000000 : ℚ)]
            pairSlope := ![(25772572034749/58320312500000 : ℚ), (505007811161/985000000000 : ℚ), (3012763753407/1484375000000 : ℚ)]
            pairLower := ![(777/2752 : ℚ), (37/112 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(107/256 : ℚ), (59/136 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1014959171489/10000000000000 : ℚ),(101495917149/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2332061507197/10000000000000 : ℚ),(1166030753599/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(77190637747/2500000000000 : ℚ),(308762550989/10000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(908124691331/10000000000000 : ℚ),(227031172833/2500000000000 : ℚ)⟩, ⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-27825876779747/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (111677948155971/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-960434382312737/14805000000000000 : ℚ), (-9523734886053/145000000000000 : ℚ), (-1848131441833/1312500000000 : ℚ)]
            pairSlope := ![(42003831850937/115664062500000 : ℚ), (101232658063/283203125000 : ℚ), (3160631441833/1312500000000 : ℚ)]
            pairLower := ![(319/1376 : ℚ), (1/4 : ℚ), (139/160 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (97/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(818408140579/10000000000000 : ℚ),(40920407029/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517027537759/2500000000000 : ℚ),(2068110151037/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(193181294853/10000000000000 : ℚ),(96590647427/5000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-10938752345707/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (43437633914763/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5591549945416249/88830000000000000 : ℚ), (-18474444341503/290000000000000 : ℚ), (-948038755711/656250000000 : ℚ)]
            pairSlope := ![(4843655584031/13879687500000 : ℚ), (6220649886503/18125000000000 : ℚ), (1604288755711/656250000000 : ℚ)]
            pairLower := ![(319/1376 : ℚ), (1/4 : ℚ), (139/160 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (97/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(781339453263/10000000000000 : ℚ),(48833715829/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30850592269/156250000000 : ℚ),(1974437905217/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44891456249/2500000000000 : ℚ),(179565824997/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-42797702402503/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (146450305986759/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29548283742157/239062500000000 : ℚ), (-244595623211371/1970000000000000 : ℚ), (-1685713310669/1171875000000 : ℚ)]
            pairSlope := ![(497858589347/933837890625 : ℚ), (32504165432151/61562500000000 : ℚ), (2857588310669/1171875000000 : ℚ)]
            pairLower := ![(1729/5504 : ℚ), (37/112 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (59/136 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1258755953013/10000000000000 : ℚ),(629377976507/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1356021351729/5000000000000 : ℚ),(2712042703459/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(438747579679/10000000000000 : ℚ),(2742172373/62500000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-16959061841341/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (57418448741929/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-463971071489083/3825000000000000 : ℚ), (-119990292666389/985000000000000 : ℚ), (-346017455587/234375000000 : ℚ)]
            pairSlope := ![(15477803442481/29882812500000 : ℚ), (505007811161/985000000000 : ℚ), (580392455587/234375000000 : ℚ)]
            pairLower := ![(1729/5504 : ℚ), (37/112 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (59/136 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605680780047/5000000000000 : ℚ),(242272312019/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2609929488269/10000000000000 : ℚ),(260992948827/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(414066945007/10000000000000 : ℚ),(25879184063/625000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 0 (31/32 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-583890483201/8000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (74397681343989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-20356208463/1000000000000 : ℚ), (-1131806371717263/17210000000000000 : ℚ), (-395927383751159/745000000000000 : ℚ)]
          pairSlope := ![(120004342931/625000000000 : ℚ), (96542706315649/268906250000000 : ℚ), (7977776675687/5820312500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (85/344 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(51/176 : ℚ), (127/352 : ℚ), (373/448 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214665618823/5000000000000 : ℚ),(429331237647/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1377734839703/10000000000000 : ℚ),(172216854963/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(14341788771/625000000000 : ℚ),(229468620337/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(17641084357/500000000000 : ℚ),(352821687141/10000000000000 : ℚ)⟩, ⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩, ⟨(1219532009129/2000000000000 : ℚ),(3048830022823/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-1134049110073/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (28593654420551/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5620709529557/290000000000000 : ℚ), (-548944525767197/8605000000000000 : ℚ), (-399476367711999/745000000000000 : ℚ)]
          pairSlope := ![(3286643749983/18125000000000 : ℚ), (185423944791327/537812500000000 : ℚ), (15944415009271/11640625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (85/344 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(51/176 : ℚ), (127/352 : ℚ), (373/448 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40501753931/1000000000000 : ℚ),(405017539311/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(129971156457/1000000000000 : ℚ),(1299711564571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(42795324549/2000000000000 : ℚ),(106988311373/5000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(331633311673/10000000000000 : ℚ),(165816655837/5000000000000 : ℚ)⟩, ⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩, ⟨(6042056039259/10000000000000 : ℚ),(302102801963/500000000000 : ℚ)⟩] }
      )
      (.split 1 (1/2 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-1097566506353/8000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (110698193866779/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-119423225809619/2060000000000000 : ℚ), (-182023554697143/1420000000000000 : ℚ), (-772459639194441/1090000000000000 : ℚ)]
            pairSlope := ![(21920378889621/64375000000000 : ℚ), (47771993026179/88750000000000 : ℚ), (27144196035677/17031250000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (467/1392 : ℚ), (39/64 : ℚ)]
            pairUpper := ![(507/1376 : ℚ), (7/16 : ℚ), (191/224 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(403517097923/5000000000000 : ℚ),(807034195847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000960231/4882812500 : ℚ),(2049966553089/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(523998015587/10000000000000 : ℚ),(130999503897/2500000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(337459549967/5000000000000 : ℚ),(134983819987/2000000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1625775036457/2500000000000 : ℚ),(6503100145829/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-10783934240671/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (43045396659243/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-28914371111123/515000000000000 : ℚ), (-44672717397549/355000000000000 : ℚ), (-782901299045629/1090000000000000 : ℚ)]
            pairSlope := ![(10513393920333/32187500000000 : ℚ), (23207227214613/44375000000000 : ℚ), (13616220351363/8515625000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (467/1392 : ℚ), (39/64 : ℚ)]
            pairUpper := ![(507/1376 : ℚ), (7/16 : ℚ), (191/224 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(770281017189/10000000000000 : ℚ),(77028101719/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122288058691/625000000000 : ℚ),(1956608939057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(62018825523/1250000000000 : ℚ),(99230120837/2000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40128341641/625000000000 : ℚ),(642053466257/10000000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-25912012615971/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (106778011831893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2972587685517/50000000000000 : ℚ), (-39631977220681/332500000000000 : ℚ), (-738902697574061/1230000000000000 : ℚ)]
            pairSlope := ![(542614559851/1562500000000 : ℚ), (21354143769477/41562500000000 : ℚ), (27888796664911/19218750000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (451/1376 : ℚ), (31/56 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (73/172 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152423603623/2000000000000 : ℚ),(190529504529/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1977370589479/10000000000000 : ℚ),(49434264737/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(123011835901/2500000000000 : ℚ),(98409468721/2000000000000 : ℚ)⟩, ⟨(25320886903/125000000000 : ℚ),(2025670952241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(988655338243/10000000000000 : ℚ),(247163834561/2500000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-10172951477833/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (41477011697341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-36006204181/625000000000 : ℚ), (-155412684372683/1330000000000000 : ℚ), (-124468434592683/205000000000000 : ℚ)]
            pairSlope := ![(104165381013/312500000000 : ℚ), (10359327272949/20781250000000 : ℚ), (1860473623911/1281250000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (451/1376 : ℚ), (31/56 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (73/172 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90829923909/1250000000000 : ℚ),(726639391273/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377063742703/2000000000000 : ℚ),(471329678379/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(46535544189/1000000000000 : ℚ),(465355441891/10000000000000 : ℚ)⟩, ⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(29599519293/312500000000 : ℚ),(947184617377/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-13324716839769/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (70245356313231/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5334765800689/274375000000000 : ℚ), (-83915760069783/1390000000000000 : ℚ), (-2456783929143/4400000000000 : ℚ)]
          pairSlope := ![(791846177749/4287109375000 : ℚ), (734531315199/2171875000000 : ℚ), (52725253671207/37812500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (43/176 : ℚ), (55/104 : ℚ)]
          pairUpper := ![(791/2816 : ℚ), (483/1408 : ℚ), (341/416 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195951718231/5000000000000 : ℚ),(391903436463/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650419965863/5000000000000 : ℚ),(1300839931727/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(895280756827/5000000000000 : ℚ),(358112302731/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(324390665867/10000000000000 : ℚ),(81097666467/2500000000000 : ℚ)⟩, ⟨(556455046067/10000000000000 : ℚ),(139113761517/2500000000000 : ℚ)⟩, ⟨(5846350257593/10000000000000 : ℚ),(2923175128797/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-1033439039603/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (26952205005869/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-81178971619749/4390000000000000 : ℚ), (-81259219783441/1390000000000000 : ℚ), (-62003293622627/110000000000000 : ℚ)]
          pairSlope := ![(1493734863137/8574218750000 : ℚ), (3520397934339/10859375000000 : ℚ), (26351642489549/18906250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (43/176 : ℚ), (55/104 : ℚ)]
          pairUpper := ![(791/2816 : ℚ), (483/1408 : ℚ), (341/416 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73817074257/2000000000000 : ℚ),(184542685643/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1225100227539/10000000000000 : ℚ),(61255011377/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(152217836577/5000000000000 : ℚ),(60887134631/2000000000000 : ℚ)⟩, ⟨(527469447133/10000000000000 : ℚ),(263734723567/5000000000000 : ℚ)⟩, ⟨(361782787263/625000000000 : ℚ),(5788524596209/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-25005709500991/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (104411063396781/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1370052420221/23750000000000 : ℚ), (-1591651029949/13600000000000 : ℚ), (-35501666408803/54500000000000 : ℚ)]
          pairSlope := ![(50350476603/148437500000 : ℚ), (2698681278557/5312500000000 : ℚ), (12941701960681/8515625000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (229/704 : ℚ), (241/416 : ℚ)]
          pairUpper := ![(47/128 : ℚ), (27/64 : ℚ), (175/208 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147092408829/2000000000000 : ℚ),(367731022073/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1933538211051/10000000000000 : ℚ),(483384552763/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩, ⟨(2290308697111/10000000000000 : ℚ),(286288587139/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(668647612717/10000000000000 : ℚ),(334323806359/5000000000000 : ℚ)⟩, ⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(6272370838859/10000000000000 : ℚ),(313618541943/500000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-9810670175779/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (40530859658817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2122724559311/38000000000000 : ℚ), (-2293900412673/20000000000000 : ℚ), (-44913507746443/68125000000000 : ℚ)]
          pairSlope := ![(96583802859/296875000000 : ℚ), (153970804317/312500000000 : ℚ), (10373439482861/6812500000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (229/704 : ℚ), (241/416 : ℚ)]
          pairUpper := ![(47/128 : ℚ), (27/64 : ℚ), (175/208 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(700762155411/10000000000000 : ℚ),(175190538853/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1842311802673/10000000000000 : ℚ),(921155901337/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩, ⟨(278580183979/1250000000000 : ℚ),(2228641471833/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(635977414489/10000000000000 : ℚ),(63597741449/1000000000000 : ℚ)⟩, ⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(6218425888317/10000000000000 : ℚ),(3109212944159/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (31/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (31/32 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 1 (1/2 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (1/2 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-20891946052251/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (93238966312929/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-44145389435111/1175000000000000 : ℚ), (-2211981692624677/32170000000000000 : ℚ), (-1312553504965317/1210000000000000 : ℚ)]
          pairSlope := ![(2380002251037/9179687500000 : ℚ), (46158944652183/125664062500000 : ℚ), (19338779667151/9453125000000 : ℚ)]
          pairLower := ![(8/43 : ℚ), (89/348 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(1729/5504 : ℚ), (127/352 : ℚ), (821/896 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122893800307/2000000000000 : ℚ),(9601078149/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1726647524313/10000000000000 : ℚ),(863323762157/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4266169693/400000000000 : ℚ),(53327121163/5000000000000 : ℚ)⟩, ⟨(25181932721/1000000000000 : ℚ),(251819327211/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(438747579679/10000000000000 : ℚ),(2742172373/62500000000 : ℚ)⟩, ⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩, ⟨(1579519143323/2000000000000 : ℚ),(987199464577/1250000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-8169450182429/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (36073741223069/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-84823856100111/2350000000000000 : ℚ), (-107358132672883/1608500000000000 : ℚ), (-670079037408807/605000000000000 : ℚ)]
          pairSlope := ![(4529538630197/18359375000000 : ℚ), (14193095533353/40212500000000 : ℚ), (781544264599/378125000000 : ℚ)]
          pairLower := ![(8/43 : ℚ), (89/348 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(1729/5504 : ℚ), (127/352 : ℚ), (821/896 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(291766077943/5000000000000 : ℚ),(583532155887/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1639715510139/10000000000000 : ℚ),(81985775507/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9805262197/1000000000000 : ℚ),(98052621971/10000000000000 : ℚ)⟩, ⟨(235222898619/10000000000000 : ℚ),(11761144931/500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(414066945007/10000000000000 : ℚ),(25879184063/625000000000 : ℚ)⟩, ⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩, ⟨(786315172039/1000000000000 : ℚ),(7863151720391/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-25344285920787/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (21059793303903/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-46556347740643/890000000000000 : ℚ), (-2211981692624677/32170000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(2195520989939/6953125000000 : ℚ), (46158944652183/125664062500000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(149/688 : ℚ), (89/348 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(119/344 : ℚ), (127/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745420174139/10000000000000 : ℚ),(37271008707/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60936901921/312500000000 : ℚ),(1949980861473/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40184091139/2500000000000 : ℚ),(160736364557/10000000000000 : ℚ)⟩, ⟨(25181932721/1000000000000 : ℚ),(251819327211/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-397839324709/3200000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (40885712401787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-22494688772803/445000000000000 : ℚ), (-107358132672883/1608500000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(2100992166291/6953125000000 : ℚ), (14193095533353/40212500000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(149/688 : ℚ), (89/348 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(119/344 : ℚ), (127/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14208547311/200000000000 : ℚ),(710427365551/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232305184101/1250000000000 : ℚ),(1858441472809/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(148899772081/10000000000000 : ℚ),(74449886041/5000000000000 : ℚ)⟩, ⟨(235222898619/10000000000000 : ℚ),(11761144931/500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/4 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-34783314221679/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (128526432662709/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-23201970374921243/276270000000000000 : ℚ), (-3577432616141/27500000000000 : ℚ), (-30827803346409399/26590000000000000 : ℚ)]
            pairSlope := ![(14419167414551/34533750000000 : ℚ), (3730549383617/6875000000000 : ℚ), (13824701421713/6491699218750 : ℚ)]
            pairLower := ![(47/172 : ℚ), (19/56 : ℚ), (2703/3328 : ℚ)]
            pairUpper := ![(2129/5440 : ℚ), (7/16 : ℚ), (415/448 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1023038653577/10000000000000 : ℚ),(511519326789/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2380119123383/10000000000000 : ℚ),(297514890423/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30111848019/1000000000000 : ℚ),(301118480191/10000000000000 : ℚ)⟩, ⟨(540165757473/10000000000000 : ℚ),(270082878737/5000000000000 : ℚ)⟩, ⟨(570281608421/1000000000000 : ℚ),(5702816084211/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(158850012143/2000000000000 : ℚ),(198562515179/2500000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(4066766408849/5000000000000 : ℚ),(8133532817699/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-13730449215221/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (50197956979841/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-22606997657474279/276270000000000000 : ℚ), (-14051098728663/110000000000000 : ℚ), (-31513486522814879/26590000000000000 : ℚ)]
            pairSlope := ![(347699558833721/863343750000000 : ℚ), (906330343317/1718750000000 : ℚ), (223738423177997/103867187500000 : ℚ)]
            pairLower := ![(47/172 : ℚ), (19/56 : ℚ), (2703/3328 : ℚ)]
            pairUpper := ![(2129/5440 : ℚ), (7/16 : ℚ), (415/448 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(490373186257/5000000000000 : ℚ),(196149274503/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456345063453/2000000000000 : ℚ),(1140862658633/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(141102882141/5000000000000 : ℚ),(282205764283/10000000000000 : ℚ)⟩, ⟨(255873513529/5000000000000 : ℚ),(511747027059/10000000000000 : ℚ)⟩, ⟨(5643811526991/10000000000000 : ℚ),(352738220437/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(757854955573/10000000000000 : ℚ),(378927477787/5000000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(4051237758979/5000000000000 : ℚ),(8102475517959/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-39973234525627/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (140288164388883/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-28517253193461999/274010000000000000 : ℚ), (-3577432616141/27500000000000 : ℚ), (-9089689227839/6103515625000 : ℚ)]
            pairSlope := ![(407462553137067/856281250000000 : ℚ), (3730549383617/6875000000000 : ℚ), (15193204852839/6103515625000 : ℚ)]
            pairLower := ![(827/2752 : ℚ), (19/56 : ℚ), (6031/6656 : ℚ)]
            pairUpper := ![(71/170 : ℚ), (7/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1175683368399/10000000000000 : ℚ),(2939208421/25000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(649482242541/2500000000000 : ℚ),(519585794033/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(77847399883/2000000000000 : ℚ),(48654624927/1250000000000 : ℚ)⟩, ⟨(540165757473/10000000000000 : ℚ),(270082878737/5000000000000 : ℚ)⟩, ⟨(7662583868793/10000000000000 : ℚ),(3831291934397/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(118330164109/1250000000000 : ℚ),(946641312873/10000000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-15819821005489/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (54932973618787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13946649419678009/137005000000000000 : ℚ), (-14051098728663/110000000000000 : ℚ), (-3733858796327/2441406250000 : ℚ)]
            pairSlope := ![(197251597862001/428140625000000 : ℚ), (906330343317/1718750000000 : ℚ), (6175265046327/2441406250000 : ℚ)]
            pairLower := ![(827/2752 : ℚ), (19/56 : ℚ), (6031/6656 : ℚ)]
            pairUpper := ![(71/170 : ℚ), (7/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282496803669/2500000000000 : ℚ),(1129987214677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(624238336577/2500000000000 : ℚ),(2496953346309/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(366527842071/10000000000000 : ℚ),(45815980259/1250000000000 : ℚ)⟩, ⟨(255873513529/5000000000000 : ℚ),(511747027059/10000000000000 : ℚ)⟩, ⟨(238278064347/312500000000 : ℚ),(1524979611821/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(906203896413/10000000000000 : ℚ),(453101948207/5000000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-34333869492837/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (127478273924763/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-49818251832719263/577220000000000000 : ℚ), (-8789141705849/70000000000000 : ℚ), (-2348943948894233/2070000000000000 : ℚ)]
            pairSlope := ![(3834451324198567/9019062500000000 : ℚ), (464141378973/875000000000 : ℚ), (169911592963/80859375000 : ℚ)]
            pairLower := ![(3047/11072 : ℚ), (467/1392 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(1091/2752 : ℚ), (25/58 : ℚ), (1649/1792 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252454922741/2500000000000 : ℚ),(201963938193/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36886074631/156250000000 : ℚ),(472141755277/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(153467077387/5000000000000 : ℚ),(12277366191/400000000000 : ℚ)⟩, ⟨(523998015587/10000000000000 : ℚ),(130999503897/2500000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(822386678527/10000000000000 : ℚ),(3212447963/39062500000 : ℚ)⟩, ⟨(128852382699/1250000000000 : ℚ),(1030819061593/10000000000000 : ℚ)⟩, ⟨(399441478169/500000000000 : ℚ),(7988829563381/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-13549770570893/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (1991063714497/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-48566452414508549/577220000000000000 : ℚ), (-163866191366551/1330000000000000 : ℚ), (-300030673266997/258750000000000 : ℚ)]
            pairSlope := ![(3700532153349987/9019062500000000 : ℚ), (10705201975329/20781250000000 : ℚ), (429495111409/202148437500 : ℚ)]
            pairLower := ![(3047/11072 : ℚ), (467/1392 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(1091/2752 : ℚ), (25/58 : ℚ), (1649/1792 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483920377531/5000000000000 : ℚ),(967840755063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2262572402837/10000000000000 : ℚ),(1131286201419/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(287758086601/10000000000000 : ℚ),(143879043301/5000000000000 : ℚ)⟩, ⟨(62018825523/1250000000000 : ℚ),(99230120837/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(392604151067/5000000000000 : ℚ),(157041660427/2000000000000 : ℚ)⟩, ⟨(247085949613/2500000000000 : ℚ),(988343798453/10000000000000 : ℚ)⟩, ⟨(7955679672591/10000000000000 : ℚ),(497229979537/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-39809252084307/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (139925533605903/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31046215839351861/288027500000000000 : ℚ), (-8789141705849/70000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(273914272310279/562553710937500 : ℚ), (464141378973/875000000000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(6719/22144 : ℚ), (467/1392 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(73/172 : ℚ), (25/58 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1170860355419/10000000000000 : ℚ),(58543017771/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1295606792647/5000000000000 : ℚ),(518242717059/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(399513201267/10000000000000 : ℚ),(99878300317/2500000000000 : ℚ)⟩, ⟨(523998015587/10000000000000 : ℚ),(130999503897/2500000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(988655338243/10000000000000 : ℚ),(247163834561/2500000000000 : ℚ)⟩, ⟨(128852382699/1250000000000 : ℚ),(1030819061593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-15753723962267/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (54786806613847/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24309916209890001/230422000000000000 : ℚ), (-163866191366551/1330000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(132692820581243/281276855468750 : ℚ), (10705201975329/20781250000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(6719/22144 : ℚ), (467/1392 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(73/172 : ℚ), (25/58 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1125265997303/10000000000000 : ℚ),(140658249663/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1245154695769/5000000000000 : ℚ),(2490309391539/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1470258157/39062500000 : ℚ),(376386088193/10000000000000 : ℚ)⟩, ⟨(62018825523/1250000000000 : ℚ),(99230120837/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(29599519293/312500000000 : ℚ),(947184617377/10000000000000 : ℚ)⟩, ⟨(247085949613/2500000000000 : ℚ),(988343798453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-4032356325931/40000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (91173720898899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3359971094551137/82630000000000000 : ℚ), (-619873293673/10000000000000 : ℚ), (-6540567697121/6500000000000 : ℚ)]
          pairSlope := ![(176367733265691/645546875000000 : ℚ), (3652170230243/10625000000000 : ℚ), (2978103585787/1523437500000 : ℚ)]
          pairLower := ![(265/1392 : ℚ), (85/344 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(229/704 : ℚ), (119/344 : ℚ), (231/256 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592993577341/10000000000000 : ℚ),(296496788671/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422100559717/2500000000000 : ℚ),(1688402238869/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(177320093/15625000000 : ℚ),(113484859521/10000000000000 : ℚ)⟩, ⟨(14341788771/625000000000 : ℚ),(229468620337/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩, ⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-7878739271911/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (7050295164759/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-808248187125057/20657500000000000 : ℚ), (-300268454667/5000000000000 : ℚ), (-5335338201571/5200000000000 : ℚ)]
          pairSlope := ![(336187911349917/1291093750000000 : ℚ), (437801023493/1328125000000 : ℚ), (1502475779201/761718750000 : ℚ)]
          pairLower := ![(265/1392 : ℚ), (85/344 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(229/704 : ℚ), (119/344 : ℚ), (231/256 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562767090849/10000000000000 : ℚ),(11255341817/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400584952543/2500000000000 : ℚ),(1602339810173/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(104452359863/10000000000000 : ℚ),(13056544983/1250000000000 : ℚ)⟩, ⟨(42795324549/2000000000000 : ℚ),(106988311373/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩, ⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-25067292414363/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (104572891832463/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-810880124445561/14060000000000000 : ℚ), (-619873293673/10000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
          pairSlope := ![(147890448883727/439375000000000 : ℚ), (3652170230243/10625000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
          pairLower := ![(207/928 : ℚ), (85/344 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(127/352 : ℚ), (119/344 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(737273306303/10000000000000 : ℚ),(11519895411/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(968267516967/5000000000000 : ℚ),(387307006787/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(174076600529/10000000000000 : ℚ),(17407660053/1000000000000 : ℚ)⟩, ⟨(14341788771/625000000000 : ℚ),(229468620337/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩, ⟨(28460269297/500000000000 : ℚ),(569205385941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-9835279435489/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (8119105642659/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-785057596547639/14060000000000000 : ℚ), (-300268454667/5000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(141794706973337/439375000000000 : ℚ), (437801023493/1328125000000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(207/928 : ℚ), (85/344 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(127/352 : ℚ), (119/344 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175629989919/2500000000000 : ℚ),(702519959677/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(922625641211/5000000000000 : ℚ),(1845251282423/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(161495905321/10000000000000 : ℚ),(80747952661/5000000000000 : ℚ)⟩, ⟨(42795324549/2000000000000 : ℚ),(106988311373/5000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩, ⟨(539782035577/10000000000000 : ℚ),(269891017789/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-33666587490371/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (125912668784427/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-324040780507339/3595000000000000 : ℚ), (-39631977220681/332500000000000 : ℚ), (-439907975608389/410000000000000 : ℚ)]
          pairSlope := ![(49220136970557/112343750000000 : ℚ), (21354143769477/41562500000000 : ℚ), (1952779625293/960937500000 : ℚ)]
          pairLower := ![(1543/5568 : ℚ), (451/1376 : ℚ), (87/112 : ℚ)]
          pairUpper := ![(13/32 : ℚ), (73/172 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198038749943/2000000000000 : ℚ),(247548437429/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11658580443/50000000000 : ℚ),(2331716088601/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39093999363/1250000000000 : ℚ),(62550398981/2000000000000 : ℚ)⟩, ⟨(123011835901/2500000000000 : ℚ),(98409468721/2000000000000 : ℚ)⟩, ⟨(20224291309/40000000000 : ℚ),(5056072827251/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(988655338243/10000000000000 : ℚ),(247163834561/2500000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-2656320277609/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (49147403168787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-316175898217949/3595000000000000 : ℚ), (-155412684372683/1330000000000000 : ℚ), (-22453572620783/20500000000000 : ℚ)]
          pairSlope := ![(47545238878287/112343750000000 : ℚ), (10359327272949/20781250000000 : ℚ), (9862891548937/4804687500000 : ℚ)]
          pairLower := ![(1543/5568 : ℚ), (451/1376 : ℚ), (87/112 : ℚ)]
          pairUpper := ![(13/32 : ℚ), (73/172 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94868581343/1000000000000 : ℚ),(948685813431/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(558493217827/2500000000000 : ℚ),(2233972871309/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(146657213077/5000000000000 : ℚ),(58662885231/2000000000000 : ℚ)⟩, ⟨(46535544189/1000000000000 : ℚ),(465355441891/10000000000000 : ℚ)⟩, ⟨(4992618508003/10000000000000 : ℚ),(1248154627001/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(29599519293/312500000000 : ℚ),(947184617377/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-39564073656929/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (139382312289309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-110908019760813/974000000000000 : ℚ), (-39631977220681/332500000000000 : ℚ), (-1133272972579/781250000000 : ℚ)]
          pairSlope := ![(384693025953/760937500000 : ℚ), (21354143769477/41562500000000 : ℚ), (1914522972579/781250000000 : ℚ)]
          pairLower := ![(1137/3712 : ℚ), (451/1376 : ℚ), (199/224 : ℚ)]
          pairUpper := ![(7/16 : ℚ), (73/172 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581824612601/5000000000000 : ℚ),(1163649225203/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2581153931283/10000000000000 : ℚ),(645288482821/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(204918772927/5000000000000 : ℚ),(81967509171/2000000000000 : ℚ)⟩, ⟨(123011835901/2500000000000 : ℚ),(98409468721/2000000000000 : ℚ)⟩, ⟨(7264967182029/10000000000000 : ℚ),(726496718203/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(988655338243/10000000000000 : ℚ),(247163834561/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-3130981669317/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (54567869131259/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-108673731318147/974000000000000 : ℚ), (-155412684372683/1330000000000000 : ℚ), (-11632752021251/7812500000000 : ℚ)]
          pairSlope := ![(18657290102451/38046875000000 : ℚ), (10359327272949/20781250000000 : ℚ), (19445252021251/7812500000000 : ℚ)]
          pairLower := ![(1137/3712 : ℚ), (451/1376 : ℚ), (199/224 : ℚ)]
          pairUpper := ![(7/16 : ℚ), (73/172 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6988798369/62500000000 : ℚ),(1118207739041/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(310044710973/1250000000000 : ℚ),(496071537557/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(386295249263/10000000000000 : ℚ),(24143453079/625000000000 : ℚ)⟩, ⟨(46535544189/1000000000000 : ℚ),(465355441891/10000000000000 : ℚ)⟩, ⟨(3611053427053/5000000000000 : ℚ),(7222106854107/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(29599519293/312500000000 : ℚ),(947184617377/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 1 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (63/64 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (63/64 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-18980941823261/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (87774095624013/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7656549285787267/206810000000000000 : ℚ), (-805746889731781/13250000000000000 : ℚ), (-315736118319631/302500000000000 : ℚ)]
          pairSlope := ![(103690557849791/403925781250000 : ℚ), (105425764493731/310546875000000 : ℚ), (18894914376507/9453125000000 : ℚ)]
          pairLower := ![(43/232 : ℚ), (57/232 : ℚ), (159/208 : ℚ)]
          pairUpper := ![(1757/5632 : ℚ), (483/1408 : ℚ), (757/832 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1395657487/25000000000 : ℚ),(558262994801/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1625446215259/10000000000000 : ℚ),(81272310763/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5278582033/500000000000 : ℚ),(105571640661/10000000000000 : ℚ)⟩, ⟨(112983378059/5000000000000 : ℚ),(225966756119/10000000000000 : ℚ)⟩, ⟨(4841737402603/10000000000000 : ℚ),(1210434350651/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(430620411349/10000000000000 : ℚ),(8612408227/200000000000 : ℚ)⟩, ⟨(556455046067/10000000000000 : ℚ),(139113761517/2500000000000 : ℚ)⟩, ⟨(7748647306681/10000000000000 : ℚ),(3874323653341/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-7409010129959/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (6779826684543/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7353761573873939/206810000000000000 : ℚ), (-780327475414571/13250000000000000 : ℚ), (-1288622131011429/1210000000000000 : ℚ)]
          pairSlope := ![(24660076893001/100981445312500 : ℚ), (33688342487657/103515625000000 : ℚ), (19077459188593/9453125000000 : ℚ)]
          pairLower := ![(43/232 : ℚ), (57/232 : ℚ), (159/208 : ℚ)]
          pairUpper := ![(1757/5632 : ℚ), (483/1408 : ℚ), (757/832 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529215009281/10000000000000 : ℚ),(264607504641/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192608712629/1250000000000 : ℚ),(1540869701033/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24259748993/2500000000000 : ℚ),(97038995973/10000000000000 : ℚ)⟩, ⟨(26331397403/1250000000000 : ℚ),(8426047169/400000000000 : ℚ)⟩, ⟨(2388569734501/5000000000000 : ℚ),(4777139469003/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(12695508159/312500000000 : ℚ),(406256261089/10000000000000 : ℚ)⟩, ⟨(527469447133/10000000000000 : ℚ),(263734723567/5000000000000 : ℚ)⟩, ⟨(1928033297581/2500000000000 : ℚ),(308485327613/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-23181619047443/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (19909694009637/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2674791478662651/52070000000000000 : ℚ), (-805746889731781/13250000000000000 : ℚ), (-785953882177/546875000000 : ℚ)]
          pairSlope := ![(126904310432559/406796875000000 : ℚ), (105425764493731/310546875000000 : ℚ), (1332828882177/546875000000 : ℚ)]
          pairLower := ![(25/116 : ℚ), (57/232 : ℚ), (367/416 : ℚ)]
          pairUpper := ![(483/1408 : ℚ), (483/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(681812324923/10000000000000 : ℚ),(170453081231/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1843490186077/10000000000000 : ℚ),(921745093039/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(79317945553/5000000000000 : ℚ),(158635891107/10000000000000 : ℚ)⟩, ⟨(112983378059/5000000000000 : ℚ),(225966756119/10000000000000 : ℚ)⟩, ⟨(7129291638387/10000000000000 : ℚ),(1782322909597/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(556455046067/10000000000000 : ℚ),(139113761517/2500000000000 : ℚ)⟩, ⟨(556455046067/10000000000000 : ℚ),(139113761517/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-9082263215239/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (7717821099461/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2583848122400657/52070000000000000 : ℚ), (-780327475414571/13250000000000000 : ℚ), (-16132604711/10937500000 : ℚ)]
          pairSlope := ![(24279170546543/81359375000000 : ℚ), (33688342487657/103515625000000 : ℚ), (27070104711/10937500000 : ℚ)]
          pairLower := ![(25/116 : ℚ), (57/232 : ℚ), (367/416 : ℚ)]
          pairUpper := ![(483/1408 : ℚ), (483/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(648733086801/10000000000000 : ℚ),(324366543401/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1754050249877/10000000000000 : ℚ),(877025124939/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18364773081/1250000000000 : ℚ),(146918184649/10000000000000 : ℚ)⟩, ⟨(26331397403/1250000000000 : ℚ),(8426047169/400000000000 : ℚ)⟩, ⟨(7084757954199/10000000000000 : ℚ),(35423789771/50000000000 : ℚ)⟩]
          upperPowers := ![⟨(527469447133/10000000000000 : ℚ),(263734723567/5000000000000 : ℚ)⟩, ⟨(527469447133/10000000000000 : ℚ),(263734723567/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/2 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-6485714492249/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (24595437558843/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-180520236271929/2170000000000000 : ℚ), (-48966610860701/410000000000000 : ℚ), (-1095809604244891/965000000000000 : ℚ)]
            pairSlope := ![(14067821915557/33906250000000 : ℚ), (1645350021203/3203125000000 : ℚ), (6339791804541/3015625000000 : ℚ)]
            pairLower := ![(253/928 : ℚ), (37/112 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(723/1856 : ℚ), (27/64 : ℚ), (383/416 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14902836609/156250000000 : ℚ),(953781542977/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1138677664761/5000000000000 : ℚ),(2277355329523/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37407258807/1250000000000 : ℚ),(299258070457/10000000000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(784355377889/10000000000000 : ℚ),(78435537789/1000000000000 : ℚ)⟩, ⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(1599980511153/2000000000000 : ℚ),(3999951277883/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-12784326554857/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (47968306296537/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-175858514494919/2170000000000000 : ℚ), (-1920169014663/16400000000000 : ℚ), (-2239515576945651/1930000000000000 : ℚ)]
            pairSlope := ![(3391622044787/8476562500000 : ℚ), (1596335316597/3203125000000 : ℚ), (32051359245789/15078125000000 : ℚ)]
            pairLower := ![(253/928 : ℚ), (37/112 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(723/1856 : ℚ), (27/64 : ℚ), (383/416 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114145772811/1250000000000 : ℚ),(913166182489/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2180377558933/10000000000000 : ℚ),(1090188779467/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(35053752151/1250000000000 : ℚ),(280430017209/10000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(37411997721/500000000000 : ℚ),(748239954421/10000000000000 : ℚ)⟩, ⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(995863883233/1250000000000 : ℚ),(1593382213173/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-7480033145939/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (134532558924039/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-165526747882623/1610000000000000 : ℚ), (-48966610860701/410000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(23749349850033/50312500000000 : ℚ), (1645350021203/3203125000000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(139/464 : ℚ), (37/112 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(289/696 : ℚ), (27/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1100004874401/10000000000000 : ℚ),(550002437201/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1245671841889/5000000000000 : ℚ),(2491343683779/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(192979606951/5000000000000 : ℚ),(385959213903/10000000000000 : ℚ)⟩, ⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-14783276289037/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (52614369720143/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-32373371257057/322000000000000 : ℚ), (-1920169014663/16400000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(5747104764411/12578125000000 : ℚ), (1596335316597/3203125000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(139/464 : ℚ), (37/112 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(289/696 : ℚ), (27/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(527974153179/5000000000000 : ℚ),(1055948306359/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1195781130003/5000000000000 : ℚ),(2391562260007/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(181692189521/5000000000000 : ℚ),(363384379043/10000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-6399715839557/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (24389590280769/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-183747020965071/2150000000000000 : ℚ), (-284161813087837/2470000000000000 : ℚ), (-252215867006451/230000000000000 : ℚ)]
            pairSlope := ![(3547250183701/8398437500000 : ℚ), (19354729287249/38593750000000 : ℚ), (5547029501923/2695312500000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (303/928 : ℚ), (657/832 : ℚ)]
            pairUpper := ![(101/256 : ℚ), (289/696 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(470567341143/5000000000000 : ℚ),(941134682287/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2258295396367/10000000000000 : ℚ),(141143462273/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152497655689/5000000000000 : ℚ),(304995311379/10000000000000 : ℚ)⟩, ⟨(243492486983/5000000000000 : ℚ),(486984973967/10000000000000 : ℚ)⟩, ⟨(2642795271907/5000000000000 : ℚ),(1057118108763/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-12611692270349/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (9511017420509/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-179095550897963/2150000000000000 : ℚ), (-278380794913159/2470000000000000 : ℚ), (-128783053499051/115000000000000 : ℚ)]
            pairSlope := ![(3422680128483/8398437500000 : ℚ), (37529563229391/77187500000000 : ℚ), (560525153851/269531250000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (303/928 : ℚ), (657/832 : ℚ)]
            pairUpper := ![(101/256 : ℚ), (289/696 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(450417581083/5000000000000 : ℚ),(900835162167/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2161594868297/10000000000000 : ℚ),(1080797434149/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(142953410939/5000000000000 : ℚ),(285906821879/10000000000000 : ℚ)⟩, ⟨(460479492673/10000000000000 : ℚ),(230239746337/5000000000000 : ℚ)⟩, ⟨(1044709670073/2000000000000 : ℚ),(2611774175183/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-37242916075713/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (26835226909461/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-113893093700039/1070000000000000 : ℚ), (-284161813087837/2470000000000000 : ℚ), (-2860565812723/1953125000000 : ℚ)]
            pairSlope := ![(4036595258409/8359375000000 : ℚ), (19354729287249/38593750000000 : ℚ), (4813690812723/1953125000000 : ℚ)]
            pairLower := ![(271/896 : ℚ), (303/928 : ℚ), (1489/1664 : ℚ)]
            pairUpper := ![(27/64 : ℚ), (289/696 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(547689942289/5000000000000 : ℚ),(1095379884579/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2484743232357/10000000000000 : ℚ),(1242371616179/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(396082321933/10000000000000 : ℚ),(198041160967/5000000000000 : ℚ)⟩, ⟨(243492486983/5000000000000 : ℚ),(486984973967/10000000000000 : ℚ)⟩, ⟨(3704006319651/5000000000000 : ℚ),(7408012639303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-14719971165001/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (52470881397099/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-111449065750347/1070000000000000 : ℚ), (-278380794913159/2470000000000000 : ℚ), (-10278770496139/6835937500000 : ℚ)]
            pairSlope := ![(977482502353/2089843750000 : ℚ), (37529563229391/77187500000000 : ℚ), (17114707996139/6835937500000 : ℚ)]
            pairLower := ![(271/896 : ℚ), (303/928 : ℚ), (1489/1664 : ℚ)]
            pairUpper := ![(27/64 : ℚ), (289/696 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131428313973/1250000000000 : ℚ),(210285302357/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149065003969/625000000000 : ℚ),(477008012701/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(186547111013/5000000000000 : ℚ),(373094222027/10000000000000 : ℚ)⟩, ⟨(460479492673/10000000000000 : ℚ),(230239746337/5000000000000 : ℚ)⟩, ⟨(7366968000593/10000000000000 : ℚ),(3683484000297/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-3598716440717/40000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (16974182705607/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-242780527898789/6795000000000000 : ℚ), (-147229545468121/2530000000000000 : ℚ), (-563147088055709/535000000000000 : ℚ)]
          pairSlope := ![(414882595204/1658935546875 : ℚ), (59169061301/179687500000 : ℚ), (2684907253461/1337500000000 : ℚ)]
          pairLower := ![(65/352 : ℚ), (43/176 : ℚ), (309/400 : ℚ)]
          pairUpper := ![(3439/11264 : ℚ), (941/2816 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264611502993/5000000000000 : ℚ),(529223005987/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392920895963/2500000000000 : ℚ),(1571683583853/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(104520353897/10000000000000 : ℚ),(52260176949/5000000000000 : ℚ)⟩, ⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(4981107537639/10000000000000 : ℚ),(124527688441/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(406253150409/10000000000000 : ℚ),(40625315041/1000000000000 : ℚ)⟩, ⟨(518422482027/10000000000000 : ℚ),(129605620507/2500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-1403331993607/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (6549097761657/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-51778286652789/1510000000000000 : ℚ), (-28491580775283/506000000000000 : ℚ), (-1149341589128939/1070000000000000 : ℚ)]
          pairSlope := ![(43816604491/184326171875 : ℚ), (28334087429/89843750000 : ℚ), (677785431399/334375000000 : ℚ)]
          pairLower := ![(65/352 : ℚ), (43/176 : ℚ), (309/400 : ℚ)]
          pairUpper := ![(3439/11264 : ℚ), (941/2816 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100237999543/2000000000000 : ℚ),(125297499429/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488431309467/10000000000000 : ℚ),(372107827367/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(960548739/100000000000 : ℚ),(96054873901/10000000000000 : ℚ)⟩, ⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(2458616809763/5000000000000 : ℚ),(4917233619527/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(95713616733/2500000000000 : ℚ),(382854466933/10000000000000 : ℚ)⟩, ⟨(245387072787/5000000000000 : ℚ),(19630965823/400000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-875643288067/8000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (96022185757317/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-82883320061797/1685000000000000 : ℚ), (-147229545468121/2530000000000000 : ℚ), (-822374711507/568750000000 : ℚ)]
          pairSlope := ![(398004801513/1316406250000 : ℚ), (59169061301/179687500000 : ℚ), (1391124711507/568750000000 : ℚ)]
          pairLower := ![(151/704 : ℚ), (43/176 : ℚ), (709/800 : ℚ)]
          pairUpper := ![(941/2816 : ℚ), (941/2816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(643855358871/10000000000000 : ℚ),(80481919859/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355637725027/2000000000000 : ℚ),(111136789071/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(156599935197/10000000000000 : ℚ),(78299967599/5000000000000 : ℚ)⟩, ⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(1443550115397/2000000000000 : ℚ),(3608875288493/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(518422482027/10000000000000 : ℚ),(129605620507/2500000000000 : ℚ)⟩, ⟨(518422482027/10000000000000 : ℚ),(129605620507/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-8567554480251/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (37182709446553/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-159984534890367/3370000000000000 : ℚ), (-28491580775283/506000000000000 : ℚ), (-211024691541/142187500000 : ℚ)]
          pairSlope := ![(1901769203741/6582031250000 : ℚ), (28334087429/89843750000 : ℚ), (353212191541/142187500000 : ℚ)]
          pairLower := ![(151/704 : ℚ), (43/176 : ℚ), (709/800 : ℚ)]
          pairUpper := ![(941/2816 : ℚ), (941/2816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(611968177159/10000000000000 : ℚ),(15299204429/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1690123156661/10000000000000 : ℚ),(845061578331/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18124740839/1250000000000 : ℚ),(144997926713/10000000000000 : ℚ)⟩, ⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(7174302467671/10000000000000 : ℚ),(896787808459/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(245387072787/5000000000000 : ℚ),(19630965823/400000000000 : ℚ)⟩, ⟨(245387072787/5000000000000 : ℚ),(19630965823/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-30985952699347/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (119503658586537/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-181080974181971/2190000000000000 : ℚ), (-142541267963243/1250000000000000 : ℚ), (-538294919298253/482500000000000 : ℚ)]
          pairSlope := ![(176791150217/427734375000 : ℚ), (4870741180481/9765625000000 : ℚ), (20069947877/9650000000 : ℚ)]
          pairLower := ![(383/1408 : ℚ), (229/704 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(199/512 : ℚ), (53/128 : ℚ), (367/400 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(911351549979/10000000000000 : ℚ),(45567577499/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(442606142913/2000000000000 : ℚ),(1106515357283/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5948939023/200000000000 : ℚ),(297446951151/10000000000000 : ℚ)⟩, ⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19490115839/250000000000 : ℚ),(779604633561/10000000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1585135500763/2000000000000 : ℚ),(990709687977/1250000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-12205312319267/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (9314832349317/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-132288699732787/1642500000000000 : ℚ), (-139618901999923/1250000000000000 : ℚ), (-1099768479268611/965000000000000 : ℚ)]
          pairSlope := ![(102283010819/256640625000 : ℚ), (1180381290979/2441406250000 : ℚ), (2535845706707/1206250000000 : ℚ)]
          pairLower := ![(383/1408 : ℚ), (229/704 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(199/512 : ℚ), (53/128 : ℚ), (367/400 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(871808022803/10000000000000 : ℚ),(217952005701/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2117007352117/10000000000000 : ℚ),(1058503676059/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(55740302767/2000000000000 : ℚ),(69675378459/2500000000000 : ℚ)⟩, ⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(148724858057/2000000000000 : ℚ),(371812145143/5000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(7891629735277/10000000000000 : ℚ),(3945814867639/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-7153954901131/40000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (5232382076331/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1294912793441/12695312500000 : ℚ), (-142541267963243/1250000000000000 : ℚ), (-46734014361/31738281250 : ℚ)]
          pairSlope := ![(5963004840441/12695312500000 : ℚ), (4870741180481/9765625000000 : ℚ), (78472295611/31738281250 : ℚ)]
          pairLower := ![(841/2816 : ℚ), (229/704 : ℚ), (115/128 : ℚ)]
          pairUpper := ![(53/128 : ℚ), (53/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1052052191341/10000000000000 : ℚ),(526026095671/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605599777353/2500000000000 : ℚ),(2422399109413/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(191386383843/5000000000000 : ℚ),(382772767687/10000000000000 : ℚ)⟩, ⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-14127161185939/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (51116129100091/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-324120758615733/3250000000000000 : ℚ), (-139618901999923/1250000000000000 : ℚ), (-307096713647/203125000000 : ℚ)]
          pairSlope := ![(5771111141543/12695312500000 : ℚ), (1180381290979/2441406250000 : ℚ), (510221713647/203125000000 : ℚ)]
          pairLower := ![(841/2816 : ℚ), (229/704 : ℚ), (115/128 : ℚ)]
          pairUpper := ![(53/128 : ℚ), (53/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1009082941851/10000000000000 : ℚ),(252270735463/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58086510341/250000000000 : ℚ),(2323460413641/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(360328986087/10000000000000 : ℚ),(45041123261/1250000000000 : ℚ)⟩, ⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,1/8,0] : Fin 4 → ℝ) i) ((![1,1,5/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![7/8,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,5/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![7/8,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,5/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart055
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,1/8,0] : Fin 4 → ℝ) i) ((![1,1,5/16,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart055.checkedPacket

#print axioms solution
