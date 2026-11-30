-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_017_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:37:00.725844+00:00
-- url     : https://prove2.me/submissions/5d78ba79-384f-4242-b7e2-96188566b2d6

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
namespace HlawkaHalfFarEta12CoverPart038
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 1 (1/2 : ℚ)) 0 (5/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (3/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-27691664048873/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (111338490165381/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-6152564348929/205312500000000 : ℚ), (-50638889225631/335000000000000 : ℚ), (-36807857699731/92500000000000 : ℚ)]
        pairSlope := ![(13801717260947/51328125000000 : ℚ), (13082320989943/20937500000000 : ℚ), (1645534896391/1445312500000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (47/152 : ℚ), (29/64 : ℚ)]
        pairUpper := ![(985/2624 : ℚ), (161/304 : ℚ), (95/128 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(407230353659/5000000000000 : ℚ),(814460707319/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2061823891951/10000000000000 : ℚ),(128863993247/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(141940220353/2000000000000 : ℚ),(354850550883/5000000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-10885016740021/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (43301722959341/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-864373763857/30000000000000 : ℚ), (-12481294025827/83750000000000 : ℚ), (-73871844614873/185000000000000 : ℚ)]
        pairSlope := ![(24072907813/93750000000 : ℚ), (25551596978951/41875000000000 : ℚ), (8176740779/7226562500 : ℚ)]
        pairLower := ![(1/8 : ℚ), (47/152 : ℚ), (29/64 : ℚ)]
        pairUpper := ![(985/2624 : ℚ), (161/304 : ℚ), (95/128 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(388750597857/5000000000000 : ℚ),(155500239143/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(393652026903/2000000000000 : ℚ),(492065033629/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(135154059611/2000000000000 : ℚ),(84471287257/1250000000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
    )
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-39936563328921/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (140207117604741/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1577040529677503/25744000000000000 : ℚ), (-455223193574737/2785625000000000 : ℚ), (-198882248283213/305000000000000 : ℚ)]
          pairSlope := ![(1551813190742061/4022500000000000 : ℚ), (451252090297179/696406250000000 : ℚ), (721095629263/476562500000 : ℚ)]
          pairLower := ![(233/1248 : ℚ), (24/73 : ℚ), (151/256 : ℚ)]
          pairUpper := ![(575/1312 : ℚ), (161/304 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117460480379/1000000000000 : ℚ),(1174604803791/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2596428103791/10000000000000 : ℚ),(162276756487/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1345834383/125000000000 : ℚ),(107666750641/10000000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1078156550979/10000000000000 : ℚ),(53907827549/500000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-15805039366337/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (54900304809889/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-957918897712869/16090000000000000 : ℚ), (-449299807465319/2785625000000000 : ℚ), (-402525412554091/610000000000000 : ℚ)]
          pairSlope := ![(93500505942909/251406250000000 : ℚ), (1764248577723693/2785625000000000 : ℚ), (361170605441/238281250000 : ℚ)]
          pairLower := ![(233/1248 : ℚ), (24/73 : ℚ), (151/256 : ℚ)]
          pairUpper := ![(575/1312 : ℚ), (161/304 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282232845827/2500000000000 : ℚ),(1128931383309/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2495468400449/10000000000000 : ℚ),(49909368009/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12375099119/1250000000000 : ℚ),(99000792953/10000000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(129323824501/1250000000000 : ℚ),(1034590596009/10000000000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-7111686737373/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (130322395966671/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-62977443383919/1130000000000000 : ℚ), (-1657462013642903/11690000000000000 : ℚ), (-538519562008111/812500000000000 : ℚ)]
          pairSlope := ![(73949213073789/203046875000000 : ℚ), (868719039310317/1461250000000000 : ℚ), (38747719769099/25390625000000 : ℚ)]
          pairLower := ![(23/128 : ℚ), (47/152 : ℚ), (841/1408 : ℚ)]
          pairUpper := ![(1127/2656 : ℚ), (79/156 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522918142453/5000000000000 : ℚ),(1045836284907/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1206688851543/5000000000000 : ℚ),(2413377703087/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(310908097813/1250000000000 : ℚ),(497452956501/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(247012420343/2500000000000 : ℚ),(988049681373/10000000000000 : ℚ)⟩, ⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-14042151735707/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (50920176145113/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12220360742357/226000000000000 : ℚ), (-407936249458641/2922500000000000 : ℚ), (-2180415872231887/3250000000000000 : ℚ)]
          pairSlope := ![(71171180126281/203046875000000 : ℚ), (423499205305059/730625000000000 : ℚ), (19411626683801/12695312500000 : ℚ)]
          pairLower := ![(23/128 : ℚ), (47/152 : ℚ), (841/1408 : ℚ)]
          pairUpper := ![(1127/2656 : ℚ), (79/156 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1003010838263/10000000000000 : ℚ),(125376354783/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2314553461141/10000000000000 : ℚ),(1157276730571/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(1211997410853/5000000000000 : ℚ),(2423994821707/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(473296811849/5000000000000 : ℚ),(946593623699/10000000000000 : ℚ)⟩, ⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-16013034906763/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (78862751469243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2168425470619/101875000000000 : ℚ), (-45811276299973/500000000000000 : ℚ), (-30056678597817/130000000000000 : ℚ)]
          pairSlope := ![(253972522067/1273437500000 : ℚ), (13963737500013/31250000000000 : ℚ), (26513567779/31738281250 : ℚ)]
          pairLower := ![(1/8 : ℚ), (13/48 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(841/2816 : ℚ), (47/112 : ℚ), (83/128 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(470971614903/10000000000000 : ℚ),(58871451863/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91276332719/625000000000 : ℚ),(292084264701/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(191386383843/5000000000000 : ℚ),(382772767687/10000000000000 : ℚ)⟩, ⟨(958904938287/10000000000000 : ℚ),(59931558643/625000000000 : ℚ)⟩, ⟨(1552436823969/5000000000000 : ℚ),(3104873647939/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-1246173733453/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (30361741240039/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19842208392223/978000000000000 : ℚ), (-44724347918887/500000000000000 : ℚ), (-44828788368353/195000000000000 : ℚ)]
          pairSlope := ![(3602296168537/19101562500000 : ℚ), (13498453347897/31250000000000 : ℚ), (12539343397/15234375000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (13/48 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(841/2816 : ℚ), (47/112 : ℚ), (83/128 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22253102383/500000000000 : ℚ),(445062047661/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(690039573637/5000000000000 : ℚ),(55203165891/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(360328986087/10000000000000 : ℚ),(45041123261/1250000000000 : ℚ)⟩, ⟨(229540622799/2500000000000 : ℚ),(918162491197/10000000000000 : ℚ)⟩, ⟨(607669352069/2000000000000 : ℚ),(1519173380173/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-28488027159017/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (113343901847739/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-114819298351/1875000000000 : ℚ), (-371917891240597/2357500000000000 : ℚ), (-566648961224789/1770000000000000 : ℚ)]
          pairSlope := ![(4165245203/11718750000 : ℚ), (3648739472679/5893750000000 : ℚ), (551207479171/553125000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (67/192 : ℚ), (53/128 : ℚ)]
          pairUpper := ![(49/128 : ℚ), (137/280 : ℚ), (221/320 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418941575867/5000000000000 : ℚ),(167576630347/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131185071583/625000000000 : ℚ),(2098961145329/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(145689636077/2500000000000 : ℚ),(582758544309/10000000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(748277175107/10000000000000 : ℚ),(187069293777/2500000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(115028172271/312500000000 : ℚ),(3680901512673/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-11203931534569/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (44104817870069/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-593798093233/10000000000000 : ℚ), (-733211370177431/4715000000000000 : ℚ), (-188797483113701/590000000000000 : ℚ)]
          pairSlope := ![(186714123357/546875000000 : ℚ), (17801053583943/29468750000000 : ℚ), (227368900821/230468750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (67/192 : ℚ), (53/128 : ℚ)]
          pairUpper := ![(49/128 : ℚ), (137/280 : ℚ), (221/320 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100035102987/1250000000000 : ℚ),(800280823897/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2004764448639/10000000000000 : ℚ),(3132444451/15625000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(55287547881/1000000000000 : ℚ),(552875478811/10000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(142640154053/2000000000000 : ℚ),(356600385133/5000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(451675282919/1250000000000 : ℚ),(3613402263353/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-5390065903283/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (109452367119033/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11199648276163691/213150000000000000 : ℚ), (-50925540076423/534000000000000 : ℚ), (-3387570555459137/7110000000000000 : ℚ)]
            pairSlope := ![(550502052395537/1665234375000000 : ℚ), (76055047496491/166875000000000 : ℚ), (34834816607327/27773437500000 : ℚ)]
            pairLower := ![(521/2656 : ℚ), (19/68 : ℚ), (65/128 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (47/112 : ℚ), (2141/2816 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(792656750481/10000000000000 : ℚ),(396328375241/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2026895687389/10000000000000 : ℚ),(202689568739/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61519963109/5000000000000 : ℚ),(123039926219/10000000000000 : ℚ)⟩, ⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(802359777421/5000000000000 : ℚ),(1604719554843/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(958904938287/10000000000000 : ℚ),(59931558643/625000000000 : ℚ)⟩, ⟨(4771521064599/10000000000000 : ℚ),(23857605323/50000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-10588291434697/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (42546786858631/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-516016546418801/10150000000000000 : ℚ), (-82911314367321/890000000000000 : ℚ), (-3409173198617009/7110000000000000 : ℚ)]
            pairSlope := ![(12568174922501/39648437500000 : ℚ), (12259515240287/27812500000000 : ℚ), (34708602675131/27773437500000 : ℚ)]
            pairLower := ![(521/2656 : ℚ), (19/68 : ℚ), (65/128 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (47/112 : ℚ), (2141/2816 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94538316381/1250000000000 : ℚ),(756306531049/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193394485721/1000000000000 : ℚ),(1933944857211/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7088536207/625000000000 : ℚ),(113416579313/10000000000000 : ℚ)⟩, ⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(155125900021/1000000000000 : ℚ),(1551259000211/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(229540622799/2500000000000 : ℚ),(918162491197/10000000000000 : ℚ)⟩, ⟨(4706586516131/10000000000000 : ℚ),(1176646629033/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-1671080997533/8000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (144241393883823/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-325913792192497/3025000000000000 : ℚ), (-256186205373121/1578750000000000 : ℚ), (-25666789631113/45000000000000 : ℚ)]
            pairSlope := ![(23544382114453/47265625000000 : ℚ), (9919413277781/15787500000000 : ℚ), (244569827113/175781250000 : ℚ)]
            pairLower := ![(2999/10624 : ℚ), (97/272 : ℚ), (287/512 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (137/280 : ℚ), (101/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(307184006899/2500000000000 : ℚ),(1228736027597/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1335568461887/5000000000000 : ℚ),(106845476951/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(164372323581/5000000000000 : ℚ),(328744647163/10000000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(5274736765713/10000000000000 : ℚ),(2637368382857/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-3309441783261/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (11305426459591/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-957584795507479/9075000000000000 : ℚ), (-202110886936669/1263000000000000 : ℚ), (-673658771559877/1170000000000000 : ℚ)]
            pairSlope := ![(17126360628809/35449218750000 : ℚ), (48412368161633/78937500000000 : ℚ), (1588534314763/1142578125000 : ℚ)]
            pairLower := ![(2999/10624 : ℚ), (97/272 : ℚ), (287/512 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (137/280 : ℚ), (101/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59097174701/500000000000 : ℚ),(1181943494021/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(642353776113/2500000000000 : ℚ),(2569415104453/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(308598002249/10000000000000 : ℚ),(1234392009/40000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(521262354503/1000000000000 : ℚ),(5212623545031/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-24247773122643/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (102407097484773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-28254373256067/610000000000000 : ℚ), (-30037902964761/350000000000000 : ℚ), (-42703749047927/85500000000000 : ℚ)]
            pairSlope := ![(581640483853/1906250000000 : ℚ), (60490019957229/142187500000000 : ℚ), (537478189831/417480468750 : ℚ)]
            pairLower := ![(3/16 : ℚ), (13/48 : ℚ), (23/44 : ℚ)]
            pairUpper := ![(127/352 : ℚ), (117/292 : ℚ), (49/64 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(713169797723/10000000000000 : ℚ),(178292449431/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1896427731199/10000000000000 : ℚ),(296316833/1562500000 : ℚ)⟩]
            lowerPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(1735173597211/10000000000000 : ℚ),(433793399303/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩, ⟨(211596332729/2500000000000 : ℚ),(846385330917/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-1901576520807/16000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (7946059378477/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13636756065671/305000000000000 : ℚ), (-522918000261/6250000000000 : ℚ), (-143364799761749/285000000000000 : ℚ)]
            pairSlope := ![(5564017463191/19062500000000 : ℚ), (1042544811429/2539062500000 : ℚ), (11432766414949/8906250000000 : ℚ)]
            pairLower := ![(3/16 : ℚ), (13/48 : ℚ), (23/44 : ℚ)]
            pairUpper := ![(127/352 : ℚ), (117/292 : ℚ), (49/64 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135826894343/2000000000000 : ℚ),(169783617929/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1805922586017/10000000000000 : ℚ),(902961293009/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(1679796564501/10000000000000 : ℚ),(839898282251/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩, ⟨(808552600631/10000000000000 : ℚ),(101069075079/1250000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-38592873893683/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (137218136627313/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-72212389165431/730000000000000 : ℚ), (-2604345469717763/17330000000000000 : ℚ), (-152974774919237/258000000000000 : ℚ)]
            pairSlope := ![(2688371253141/5703125000000 : ℚ), (8091640358967/13539062500000 : ℚ), (5733402003527/4031250000000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (67/192 : ℚ), (101/176 : ℚ)]
            pairUpper := ![(7/16 : ℚ), (69/146 : ℚ), (127/160 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1135084526283/10000000000000 : ℚ),(283771131571/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2541076604209/10000000000000 : ℚ),(254107660421/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152497655689/5000000000000 : ℚ),(304995311379/10000000000000 : ℚ)⟩, ⟨(145689636077/2500000000000 : ℚ),(582758544309/10000000000000 : ℚ)⟩, ⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-15263592442039/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (53695879567583/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2824368911953/29200000000000 : ℚ), (-512903087701373/3466000000000000 : ℚ), (-26951988440921/45000000000000 : ℚ)]
            pairSlope := ![(650775351191/1425781250000 : ℚ), (19716317033319/33847656250000 : ℚ), (31996217011/22500000000 : ℚ)]
            pairLower := ![(123/448 : ℚ), (67/192 : ℚ), (101/176 : ℚ)]
            pairUpper := ![(7/16 : ℚ), (69/146 : ℚ), (127/160 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1090256603001/10000000000000 : ℚ),(545128301501/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1220360899263/5000000000000 : ℚ),(2440721798527/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(142953410939/5000000000000 : ℚ),(285906821879/10000000000000 : ℚ)⟩, ⟨(55287547881/1000000000000 : ℚ),(552875478811/10000000000000 : ℚ)⟩, ⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-53085901071299/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (167724937041723/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-783565980660147/7390000000000000 : ℚ), (-455223193574737/2785625000000000 : ℚ), (-78591276071667/80000000000000 : ℚ)]
          pairSlope := ![(300542555578707/577343750000000 : ℚ), (451252090297179/696406250000000 : ℚ), (724909436521/375000000000 : ℚ)]
          pairLower := ![(155/624 : ℚ), (24/73 : ℚ), (93/128 : ℚ)]
          pairUpper := ![(1315/2624 : ℚ), (161/304 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1561350031507/10000000000000 : ℚ),(390337507877/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194126084539/625000000000 : ℚ),(24848138821/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(116377010617/5000000000000 : ℚ),(46550804247/2000000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(309690002377/2000000000000 : ℚ),(774225005943/5000000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-21119961976019/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (66022410795143/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-107565210572581/1034600000000000 : ℚ), (-449299807465319/2785625000000000 : ℚ), (-80109455041639/80000000000000 : ℚ)]
          pairSlope := ![(2044765341262527/4041406250000000 : ℚ), (1764248577723693/2785625000000000 : ℚ), (3656260390193/1875000000000 : ℚ)]
          pairLower := ![(155/624 : ℚ), (24/73 : ℚ), (93/128 : ℚ)]
          pairUpper := ![(1315/2624 : ℚ), (161/304 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1508568712571/10000000000000 : ℚ),(377142178143/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1500509336253/5000000000000 : ℚ),(3001018672507/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(217097363033/10000000000000 : ℚ),(108548681517/5000000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(747937468653/5000000000000 : ℚ),(1495874937307/10000000000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.split 1 (5/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-69124996825681/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (198056184798411/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12411962589785369/78010000000000000 : ℚ), (-4856615037440677/27330000000000000 : ℚ), (-35087862643/24609375000 : ℚ)]
            pairSlope := ![(158389455245723/243781250000000 : ℚ), (230577590665039/341625000000000 : ℚ), (59697237643/24609375000 : ℚ)]
            pairLower := ![(129/416 : ℚ), (53/151 : ℚ), (449/512 : ℚ)]
            pairUpper := ![(173/316 : ℚ), (161/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203308814193/1000000000000 : ℚ),(2033088141931/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458463390737/1250000000000 : ℚ),(3667707125897/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21184110321/500000000000 : ℚ),(423682206421/10000000000000 : ℚ)⟩, ⟨(11839601523/200000000000 : ℚ),(591980076151/10000000000000 : ℚ)⟩, ⟨(7015138117849/10000000000000 : ℚ),(140302762357/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(196593590891/1000000000000 : ℚ),(1965935908911/10000000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-27635817809849/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (78343939801787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-26402846603641/168125000000000 : ℚ), (-2399650164269083/13665000000000000 : ℚ), (-300049546007/205078125000 : ℚ)]
            pairSlope := ![(26702169443703/42031250000000 : ℚ), (1127988775442227/1708125000000000 : ℚ), (505127671007/205078125000 : ℚ)]
            pairLower := ![(129/416 : ℚ), (53/151 : ℚ), (449/512 : ℚ)]
            pairUpper := ![(173/316 : ℚ), (161/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123374186651/625000000000 : ℚ),(1973986986417/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(445136021601/1250000000000 : ℚ),(3561088172809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(399590398317/10000000000000 : ℚ),(199795199159/5000000000000 : ℚ)⟩, ⟨(561787454209/10000000000000 : ℚ),(56178745421/1000000000000 : ℚ)⟩, ⟨(6969233973957/10000000000000 : ℚ),(3484616986979/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1907599967679/10000000000000 : ℚ),(5961249899/31250000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-68224504604563/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (196427747243007/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12710839933812769/72210000000000000 : ℚ), (-205384130821/1325000000000 : ℚ), (-238633440841/170898437500 : ℚ)]
            pairSlope := ![(1556669513981869/2256562500000000 : ℚ), (5154138981267/8281250000000 : ℚ), (409531878341/170898437500 : ℚ)]
            pairLower := ![(239/736 : ℚ), (24/73 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(185/328 : ℚ), (149/292 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2006603076603/10000000000000 : ℚ),(501650769151/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(363755087487/1000000000000 : ℚ),(3637550874871/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(479848601987/10000000000000 : ℚ),(119962150497/2500000000000 : ℚ)⟩, ⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(213061160727/1000000000000 : ℚ),(2130611607271/10000000000000 : ℚ)⟩, ⟨(1625807886111/10000000000000 : ℚ),(50806496441/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-5453836636687/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (77680922929357/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3142036729903691/18052500000000000 : ℚ), (-1012373629639/6625000000000 : ℚ), (-244788849971/170898437500 : ℚ)]
            pairSlope := ![(1524702408279329/2256562500000000 : ℚ), (1006243791763/1656250000000 : ℚ), (415687287471/170898437500 : ℚ)]
            pairLower := ![(239/736 : ℚ), (24/73 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(185/328 : ℚ), (149/292 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(389559759763/2000000000000 : ℚ),(60868712463/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3530951042243/10000000000000 : ℚ),(882737760561/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56700939009/1250000000000 : ℚ),(453607512073/10000000000000 : ℚ)⟩, ⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(82818845903/400000000000 : ℚ),(258808893447/1250000000000 : ℚ)⟩, ⟨(1572024812799/10000000000000 : ℚ),(245628877/1562500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-38777672621993/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (27526294689597/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1367652582064541/18590000000000000 : ℚ), (-223037007024611/1925000000000000 : ℚ), (-936692102069209/962000000000000 : ℚ)]
            pairSlope := ![(57917156872167/145234375000000 : ℚ), (7680053824287/15039062500000 : ℚ), (9013049275307/4697265625000 : ℚ)]
            pairLower := ![(15/64 : ℚ), (47/152 : ℚ), (515/704 : ℚ)]
            pairUpper := ![(4349/10624 : ℚ), (137/312 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(570259891499/5000000000000 : ℚ),(1140519782999/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2548730989777/10000000000000 : ℚ),(1274365494889/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(2149826159017/5000000000000 : ℚ),(859930463607/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(896754641539/10000000000000 : ℚ),(44837732077/500000000000 : ℚ)⟩, ⟨(1083747546969/10000000000000 : ℚ),(108374754697/1000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-15338037654503/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (53862390167069/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-60485133961337/845000000000000 : ℚ), (-109304535037083/962500000000000 : ℚ), (-59661385103677/60125000000000 : ℚ)]
            pairSlope := ![(1268677814127/3300781250000 : ℚ), (119226049648407/240625000000000 : ℚ), (36358571262893/18789062500000 : ℚ)]
            pairLower := ![(15/64 : ℚ), (47/152 : ℚ), (515/704 : ℚ)]
            pairUpper := ![(4349/10624 : ℚ), (137/312 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1095574118177/10000000000000 : ℚ),(547787059089/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2448290462139/10000000000000 : ℚ),(122414523107/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(4232968798019/10000000000000 : ℚ),(211648439901/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(857588010049/10000000000000 : ℚ),(17151760201/200000000000 : ℚ)⟩, ⟨(1040055287237/10000000000000 : ℚ),(520027643619/5000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-55207359519371/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (171914511567321/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47137365564399/348100000000000 : ℚ), (-5462228605846613/29210000000000000 : ℚ), (-4515872671081581/4330000000000000 : ℚ)]
            pairSlope := ![(19354977882713/33994140625000 : ℚ), (312084819615777/456406250000000 : ℚ), (33816606358051/16914062500000 : ℚ)]
            pairLower := ![(81/256 : ℚ), (233/608 : ℚ), (2141/2816 : ℚ)]
            pairUpper := ![(2551/5312 : ℚ), (79/156 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324749173643/2000000000000 : ℚ),(202968233527/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3183602066061/10000000000000 : ℚ),(1591801033031/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(4771521064599/10000000000000 : ℚ),(23857605323/50000000000 : ℚ)⟩]
            upperPowers := ![⟨(276026929719/2000000000000 : ℚ),(345033662149/2500000000000 : ℚ)⟩, ⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-4395983507207/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (67720697532279/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1158712454490627/8702500000000000 : ℚ), (-675008840928743/3651250000000000 : ℚ), (-2303857096024129/2165000000000000 : ℚ)]
            pairSlope := ![(7537104818819/13597656250000 : ℚ), (152682726294891/228203125000000 : ℚ), (17072005532197/8457031250000 : ℚ)]
            pairLower := ![(81/256 : ℚ), (233/608 : ℚ), (2141/2816 : ℚ)]
            pairUpper := ![(2551/5312 : ℚ), (79/156 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(313998821943/2000000000000 : ℚ),(392498527429/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1539106762097/5000000000000 : ℚ),(615642704839/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(4706586516131/10000000000000 : ℚ),(1176646629033/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1330436278251/10000000000000 : ℚ),(332609069563/2500000000000 : ℚ)⟩, ⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-10219061505053/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (163737039642093/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2304836464025747/19530000000000000 : ℚ), (-223037007024611/1925000000000000 : ℚ), (-413935097201/295312500000 : ℚ)]
            pairSlope := ![(80793155476163/152578125000000 : ℚ), (7680053824287/15039062500000 : ℚ), (709247597201/295312500000 : ℚ)]
            pairLower := ![(37/128 : ℚ), (47/152 : ℚ), (1219/1408 : ℚ)]
            pairUpper := ![(157/332 : ℚ), (137/312 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751401581253/5000000000000 : ℚ),(1502803162507/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3032167400779/10000000000000 : ℚ),(151608370039/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(6776147285449/10000000000000 : ℚ),(135522945709/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(330975802747/2500000000000 : ℚ),(1323903210989/10000000000000 : ℚ)⟩, ⟨(1083747546969/10000000000000 : ℚ),(108374754697/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-4062726416453/16000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (12881406842271/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2261363754953837/19530000000000000 : ℚ), (-109304535037083/962500000000000 : ℚ), (-849280566539/590625000000 : ℚ)]
            pairSlope := ![(78505067025407/152578125000000 : ℚ), (119226049648407/240625000000000 : ℚ), (1439905566539/590625000000 : ℚ)]
            pairLower := ![(37/128 : ℚ), (47/152 : ℚ), (1219/1408 : ℚ)]
            pairUpper := ![(157/332 : ℚ), (137/312 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9068585751/62500000000 : ℚ),(1450973720161/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(365949058019/1250000000000 : ℚ),(2927592464153/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(3363743674387/5000000000000 : ℚ),(269099493951/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(637623505001/5000000000000 : ℚ),(1275247010003/10000000000000 : ℚ)⟩, ⟨(1040055287237/10000000000000 : ℚ),(520027643619/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-68587081311457/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (197084377532079/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13822382972375443/72630000000000000 : ℚ), (-5462228605846613/29210000000000000 : ℚ), (-393504383978/274658203125 : ℚ)]
            pairSlope := ![(24878796177331/35463867187500 : ℚ), (312084819615777/456406250000000 : ℚ), (668162587103/274658203125 : ℚ)]
            pairLower := ![(187/512 : ℚ), (233/608 : ℚ), (4957/5632 : ℚ)]
            pairUpper := ![(89/166 : ℚ), (79/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1008633548697/5000000000000 : ℚ),(403453419479/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1824855347519/5000000000000 : ℚ),(3649710695039/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(1416876287619/2000000000000 : ℚ),(442773839881/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(929033093721/5000000000000 : ℚ),(1858066187443/10000000000000 : ℚ)⟩, ⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-27416795263981/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (77948249979677/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6837463536227441/36315000000000000 : ℚ), (-675008840928743/3651250000000000 : ℚ), (-6461352357877/4394531250000 : ℚ)]
            pairSlope := ![(48734701625309/70927734375000 : ℚ), (152682726294891/228203125000000 : ℚ), (10855883607877/4394531250000 : ℚ)]
            pairLower := ![(187/512 : ℚ), (233/608 : ℚ), (4957/5632 : ℚ)]
            pairUpper := ![(89/166 : ℚ), (79/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979171259427/5000000000000 : ℚ),(391668503771/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3543102271803/10000000000000 : ℚ),(885775567951/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(3519652235289/5000000000000 : ℚ),(7039304470579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1801047953313/10000000000000 : ℚ),(900523976657/5000000000000 : ℚ)⟩, ⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 3 (3/4 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-40745875988261/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (141989426413407/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7610946705872903/74455000000000000 : ℚ), (-50925540076423/534000000000000 : ℚ), (-4933953662788489/5865000000000000 : ℚ)]
          pairSlope := ![(142091185589067/290839843750000 : ℚ), (76055047496491/166875000000000 : ℚ), (20169129945239/11455078125000 : ℚ)]
          pairLower := ![(355/1328 : ℚ), (19/68 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(1291/2816 : ℚ), (47/112 : ℚ), (4957/5632 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11984081173/100000000000 : ℚ),(1198408117301/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262943382247/1000000000000 : ℚ),(2629433822471/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(283779977973/10000000000000 : ℚ),(141889988987/5000000000000 : ℚ)⟩, ⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1217566520727/10000000000000 : ℚ),(152195815091/1250000000000 : ℚ)⟩, ⟨(958904938287/10000000000000 : ℚ),(59931558643/625000000000 : ℚ)⟩, ⟨(1416876287619/2000000000000 : ℚ),(442773839881/625000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-16131319854577/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (55618855851669/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2793589384248551/27920625000000000 : ℚ), (-82911314367321/890000000000000 : ℚ), (-835902900669661/977500000000000 : ℚ)]
          pairSlope := ![(413286322136831/872519531250000 : ℚ), (12259515240287/27812500000000 : ℚ), (13527491659759/7636718750000 : ℚ)]
          pairLower := ![(355/1328 : ℚ), (19/68 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(1291/2816 : ℚ), (47/112 : ℚ), (4957/5632 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288059283117/2500000000000 : ℚ),(1152237132469/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2528129811439/10000000000000 : ℚ),(31601622643/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(265664340847/10000000000000 : ℚ),(16604021303/625000000000 : ℚ)⟩, ⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1171001300621/10000000000000 : ℚ),(585500650311/5000000000000 : ℚ)⟩, ⟨(229540622799/2500000000000 : ℚ),(918162491197/10000000000000 : ℚ)⟩, ⟨(3519652235289/5000000000000 : ℚ),(7039304470579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-11475992058241/40000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (176143729525803/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-539298935135437/3145000000000000 : ℚ), (-256186205373121/1578750000000000 : ℚ), (-147181742819019/160000000000000 : ℚ)]
          pairSlope := ![(8112054307229/12285156250000 : ℚ), (9919413277781/15787500000000 : ℚ), (1159836298127/625000000000 : ℚ)]
          pairLower := ![(1837/5312 : ℚ), (97/272 : ℚ), (181/256 : ℚ)]
          pairUpper := ![(67/128 : ℚ), (137/280 : ℚ), (229/256 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421911472729/2500000000000 : ℚ),(1687645890917/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(407740114643/1250000000000 : ℚ),(652384183429/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(113743853761/2000000000000 : ℚ),(284359634403/5000000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(7401298090753/10000000000000 : ℚ),(3700649045377/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-22861238630353/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (69436289220243/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3195542657517563/18870000000000000 : ℚ), (-202110886936669/1263000000000000 : ℚ), (-449533869708047/480000000000000 : ℚ)]
          pairSlope := ![(23795434525007/36855468750000 : ℚ), (48412368161633/78937500000000 : ℚ), (3505772438627/1875000000000 : ℚ)]
          pairLower := ![(1837/5312 : ℚ), (97/272 : ℚ), (181/256 : ℚ)]
          pairUpper := ![(67/128 : ℚ), (137/280 : ℚ), (229/256 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(408236404113/2500000000000 : ℚ),(1632945616453/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(789048741139/2500000000000 : ℚ),(3156194964557/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(269656256841/5000000000000 : ℚ),(539312513683/10000000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(7360167057031/10000000000000 : ℚ),(920020882129/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-35594143634789/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (130404785125527/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6894976413037/80000000000000 : ℚ), (-30037902964761/350000000000000 : ℚ), (-19497465197737/22640000000000 : ℚ)]
          pairSlope := ![(8789622121181/20000000000000 : ℚ), (60490019957229/142187500000000 : ℚ), (19727812645123/11054687500000 : ℚ)]
          pairLower := ![(1/4 : ℚ), (13/48 : ℚ), (15/22 : ℚ)]
          pairUpper := ![(19/44 : ℚ), (117/292 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261721644373/2500000000000 : ℚ),(1046886577493/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9659613713/40000000000 : ℚ),(2414903428251/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(111110520717/312500000000 : ℚ),(711107332589/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(211596332729/2500000000000 : ℚ),(846385330917/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-14056515002331/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (50953314738821/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1345556139597/16000000000000 : ℚ), (-522918000261/6250000000000 : ℚ), (-2478411277997073/2830000000000000 : ℚ)]
          pairSlope := ![(8495547650953/20000000000000 : ℚ), (1042544811429/2539062500000 : ℚ), (9927336179959/5527343750000 : ℚ)]
          pairLower := ![(1/4 : ℚ), (13/48 : ℚ), (15/22 : ℚ)]
          pairUpper := ![(19/44 : ℚ), (117/292 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1004036785879/10000000000000 : ℚ),(25100919647/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(463211952171/2000000000000 : ℚ),(289507470107/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(872024323247/2500000000000 : ℚ),(3488097292989/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(808552600631/10000000000000 : ℚ),(101069075079/1250000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-51659946328107/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (164873977161093/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14396328680453/95000000000000 : ℚ), (-2604345469717763/17330000000000000 : ℚ), (-3336035979713/3554687500000 : ℚ)]
          pairSlope := ![(7254042147233/11875000000000 : ℚ), (8091640358967/13539062500000 : ℚ), (37373623921293/19906250000000 : ℚ)]
          pairLower := ![(37/112 : ℚ), (67/192 : ℚ), (63/88 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (69/146 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1519410186119/10000000000000 : ℚ),(37985254653/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3053221799279/10000000000000 : ℚ),(38165272491/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(145689636077/2500000000000 : ℚ),(582758544309/10000000000000 : ℚ)⟩, ⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-20542292235581/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (12973491299857/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14184738812821/95000000000000 : ℚ), (-512903087701373/3466000000000000 : ℚ), (-173955312894697/182000000000000 : ℚ)]
          pairSlope := ![(7076643325871/11875000000000 : ℚ), (19716317033319/33847656250000 : ℚ), (37668017776301/19906250000000 : ℚ)]
          pairLower := ![(37/112 : ℚ), (67/192 : ℚ), (63/88 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (69/146 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(733653294127/5000000000000 : ℚ),(293461317651/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2948520749967/10000000000000 : ℚ),(184282546873/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(55287547881/1000000000000 : ℚ),(552875478811/10000000000000 : ℚ)⟩, ⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-58740261447871/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (178761531534399/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13775994437871401/82890000000000000 : ℚ), (-1934038688071711/18110000000000000 : ℚ), (-102800067021/75195312500 : ℚ)]
            pairSlope := ![(336519104860579/518062500000000 : ℚ), (546687419556999/1131875000000000 : ℚ), (177995379521/75195312500 : ℚ)]
            pairLower := ![(899/2656 : ℚ), (43/141 : ℚ), (435/512 : ℚ)]
            pairUpper := ![(71/136 : ℚ), (47/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(345530949693/2000000000000 : ℚ),(863827374233/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1655199366059/5000000000000 : ℚ),(3310398732119/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(107340934641/2000000000000 : ℚ),(268352336603/5000000000000 : ℚ)⟩, ⟨(40501697521/1000000000000 : ℚ),(405016975211/10000000000000 : ℚ)⟩, ⟨(6440092409579/10000000000000 : ℚ),(322004620479/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(34583781973/200000000000 : ℚ),(1729189098651/10000000000000 : ℚ)⟩, ⟨(958904938287/10000000000000 : ℚ),(59931558643/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-23413364505591/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (70498815532629/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2719594019736889/16578000000000000 : ℚ), (-473139262078963/4527500000000000 : ℚ), (-1054133976503/751953125000 : ℚ)]
            pairSlope := ![(205563025073851/323789062500000 : ℚ), (529520111470539/1131875000000000 : ℚ), (1806087101503/751953125000 : ℚ)]
            pairLower := ![(899/2656 : ℚ), (43/141 : ℚ), (435/512 : ℚ)]
            pairUpper := ![(71/136 : ℚ), (47/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1672383178969/10000000000000 : ℚ),(167238317897/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3204491615119/10000000000000 : ℚ),(40056145189/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(50840751081/1000000000000 : ℚ),(508407510811/10000000000000 : ℚ)⟩, ⟨(381667950699/10000000000000 : ℚ),(3816679507/100000000000 : ℚ)⟩, ⟨(6387825796993/10000000000000 : ℚ),(3193912898497/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(836947979569/5000000000000 : ℚ),(1673895959139/10000000000000 : ℚ)⟩, ⟨(229540622799/2500000000000 : ℚ),(918162491197/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-76673706935027/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (211411632499839/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12592368511579061/51189000000000000 : ℚ), (-1907770536919607/10842500000000000 : ℚ), (-1882017279529/1342773437500 : ℚ)]
            pairSlope := ![(327930458779289/399914062500000 : ℚ), (88945115725767/135531250000000 : ℚ), (3224790717029/1342773437500 : ℚ)]
            pairLower := ![(4349/10624 : ℚ), (107/282 : ℚ), (1773/2048 : ℚ)]
            pairUpper := ![(197/340 : ℚ), (137/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2255109027499/10000000000000 : ℚ),(902043611/4000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1957515115739/5000000000000 : ℚ),(3915030231479/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(896754641539/10000000000000 : ℚ),(44837732077/500000000000 : ℚ)⟩, ⟨(29222919291/400000000000 : ℚ),(182643245569/2500000000000 : ℚ)⟩, ⟨(677520928297/1000000000000 : ℚ),(6775209282971/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2291214423733/10000000000000 : ℚ),(1145607211867/5000000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-30712643619977/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (83787536575787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15018603799845743/61426800000000000 : ℚ), (-1507036779072613/8674000000000000 : ℚ), (-43879266473/30517578125 : ℚ)]
            pairSlope := ![(387164607713459/479896875000000 : ℚ), (695368056398673/1084250000000000 : ℚ), (74396844598/30517578125 : ℚ)]
            pairLower := ![(4349/10624 : ℚ), (107/282 : ℚ), (1773/2048 : ℚ)]
            pairUpper := ![(197/340 : ℚ), (137/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274220032321/1250000000000 : ℚ),(2193760258569/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238032774363/625000000000 : ℚ),(3808524389809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(857588010049/10000000000000 : ℚ),(17151760201/200000000000 : ℚ)⟩, ⟨(348008895457/5000000000000 : ℚ),(139203558183/2000000000000 : ℚ)⟩, ⟨(6726538837687/10000000000000 : ℚ),(840817354711/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1114769567947/5000000000000 : ℚ),(445907827179/2000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-57879176651557/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (177107077982601/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13663690667774881/75010000000000000 : ℚ), (-907282270629997/10410000000000000 : ℚ), (-14635203943/10937500000 : ℚ)]
            pairSlope := ![(805598827546689/1172031250000000 : ℚ), (34676097418069/81328125000000 : ℚ), (25572703943/10937500000 : ℚ)]
            pairLower := ![(641/1824 : ℚ), (19/68 : ℚ), (107/128 : ℚ)]
            pairUpper := ![(379/704 : ℚ), (211/536 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(425582181261/2500000000000 : ℚ),(340465745009/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3279760703381/10000000000000 : ℚ),(1639880351691/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(148487411533/2500000000000 : ℚ),(593949646133/10000000000000 : ℚ)⟩, ⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(1878796261039/10000000000000 : ℚ),(23484953263/125000000000 : ℚ)⟩, ⟨(403448125017/5000000000000 : ℚ),(161379250007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-23063835223447/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (69827244169727/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1039199858598057/5770000000000000 : ℚ), (-884566090292033/10410000000000000 : ℚ), (-2250264619649/1640625000000 : ℚ)]
            pairSlope := ![(60665860542507/90156250000000 : ℚ), (133864176504617/325312500000000 : ℚ), (3890889619649/1640625000000 : ℚ)]
            pairLower := ![(641/1824 : ℚ), (19/68 : ℚ), (107/128 : ℚ)]
            pairUpper := ![(379/704 : ℚ), (211/536 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1647416801673/10000000000000 : ℚ),(823708400837/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1586982822039/5000000000000 : ℚ),(3173965644079/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(140922810631/2500000000000 : ℚ),(22547649701/400000000000 : ℚ)⟩, ⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1821516102257/10000000000000 : ℚ),(910758051129/5000000000000 : ℚ)⟩, ⟨(77014691557/1000000000000 : ℚ),(770146915571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-75769809388149/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (209838957434343/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1664157738854589/6305000000000000 : ℚ), (-1518604709850407/10005000000000000 : ℚ), (-80592203923/58593750000 : ℚ)]
            pairSlope := ![(8440346442603/9851562500000 : ℚ), (187250231027927/312656250000000 : ℚ), (139185953923/58593750000 : ℚ)]
            pairLower := ![(3071/7296 : ℚ), (97/272 : ℚ), (437/512 : ℚ)]
            pairUpper := ![(19/32 : ℚ), (125/268 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(557130951383/2500000000000 : ℚ),(2228523805533/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1942953309577/5000000000000 : ℚ),(777181323831/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(966777369991/10000000000000 : ℚ),(120847171249/1250000000000 : ℚ)⟩, ⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(255107417837/2000000000000 : ℚ),(637768544593/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-30343911233059/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (83145985787073/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-414033879759143/1576250000000000 : ℚ), (-2990972463257119/20010000000000000 : ℚ), (-688746515661/488281250000 : ℚ)]
            pairSlope := ![(41573769878367/49257812500000 : ℚ), (730008436630439/1250625000000000 : ℚ), (1177027765661/488281250000 : ℚ)]
            pairLower := ![(3071/7296 : ℚ), (97/272 : ℚ), (437/512 : ℚ)]
            pairUpper := ![(19/32 : ℚ), (125/268 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2167422230931/10000000000000 : ℚ),(541855557733/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3779362990321/10000000000000 : ℚ),(1889681495161/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(925840608577/10000000000000 : ℚ),(462920304289/5000000000000 : ℚ)⟩, ⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(61390596969/500000000000 : ℚ),(1227811939381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-49809018768799/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (161129487457251/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-23830038616273/167500000000000 : ℚ), (-30037902964761/350000000000000 : ℚ), (-11800325883989/8750000000000 : ℚ)]
          pairSlope := ![(6215246232371/10468750000000 : ℚ), (60490019957229/142187500000000 : ℚ), (20550325883989/8750000000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (13/48 : ℚ), (37/44 : ℚ)]
          pairUpper := ![(177/352 : ℚ), (117/292 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1464971140257/10000000000000 : ℚ),(732485570129/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745969849339/2500000000000 : ℚ),(2983879397357/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(312530655941/2000000000000 : ℚ),(781326639853/5000000000000 : ℚ)⟩, ⟨(211596332729/2500000000000 : ℚ),(846385330917/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-19792902944371/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (63351417507939/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9383813147399/67000000000000 : ℚ), (-522918000261/6250000000000 : ℚ), (-12097494469021/8750000000000 : ℚ)]
          pairSlope := ![(6059264985367/10468750000000 : ℚ), (1042544811429/2539062500000 : ℚ), (20847494469021/8750000000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (13/48 : ℚ), (37/44 : ℚ)]
          pairUpper := ![(177/352 : ℚ), (117/292 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1413778781739/10000000000000 : ℚ),(70688939087/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(719902471681/2500000000000 : ℚ),(115184395469/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1509851232843/10000000000000 : ℚ),(377462808211/2500000000000 : ℚ)⟩, ⟨(808552600631/10000000000000 : ℚ),(101069075079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-67211840794389/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (194586919489431/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17286019625561/79000000000000 : ℚ), (-2604345469717763/17330000000000000 : ℚ), (-21639531631327/15625000000000 : ℚ)]
          pairSlope := ![(590196292273/771484375000 : ℚ), (8091640358967/13539062500000 : ℚ), (37264531631327/15625000000000 : ℚ)]
          pairLower := ![(173/448 : ℚ), (67/192 : ℚ), (151/176 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (69/146 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494204711723/2500000000000 : ℚ),(1976818846893/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1801730736013/5000000000000 : ℚ),(3603461472027/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(766079499497/10000000000000 : ℚ),(383039749749/5000000000000 : ℚ)⟩, ⟨(145689636077/2500000000000 : ℚ),(582758544309/10000000000000 : ℚ)⟩, ⟨(3306157653121/5000000000000 : ℚ),(6612315306243/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-5371397018881/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (15386325258887/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-85726473172457/395000000000000 : ℚ), (-512903087701373/3466000000000000 : ℚ), (-11097285932829/7812500000000 : ℚ)]
          pairSlope := ![(4636213023841/6171875000000 : ℚ), (19716317033319/33847656250000 : ℚ), (18909785932829/7812500000000 : ℚ)]
          pairLower := ![(173/448 : ℚ), (67/192 : ℚ), (151/176 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (69/146 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191835607817/1000000000000 : ℚ),(1918356078171/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(874223026073/2500000000000 : ℚ),(3496892104293/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩, ⟨(55287547881/1000000000000 : ℚ),(552875478811/10000000000000 : ℚ)⟩, ⟨(6561857103121/10000000000000 : ℚ),(3280928551561/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-55116077492609/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (171735484354281/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-122005278320519/971250000000000 : ℚ), (-34754273627317/113200000000000 : ℚ), (-151371821541699/265000000000000 : ℚ)]
            pairSlope := ![(8201118993607/15175781250000 : ℚ), (82184770181749/88437500000000 : ℚ), (114821224799/82812500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (69/146 : ℚ), (73/128 : ℚ)]
            pairUpper := ![(2417/5248 : ℚ), (19/32 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(810530551361/5000000000000 : ℚ),(1621061102723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3180286747301/10000000000000 : ℚ),(1590143373651/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1232717680291/10000000000000 : ℚ),(308179420073/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-21942902631451/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (67648101913689/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19164923814607/155400000000000 : ℚ), (-866766239236607/2830000000000000 : ℚ), (-305583771640587/530000000000000 : ℚ)]
            pairSlope := ![(398559909031/758789062500 : ℚ), (81136809090133/88437500000000 : ℚ), (358489720879/258789062500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (69/146 : ℚ), (73/128 : ℚ)]
            pairUpper := ![(2417/5248 : ℚ), (19/32 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1567350187959/10000000000000 : ℚ),(39183754699/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3074913723349/10000000000000 : ℚ),(61498274467/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1185844561329/10000000000000 : ℚ),(118584456133/1000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-67999728642423/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (196020026545833/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-27883728399715379/157480000000000000 : ℚ), (-34754273627317/113200000000000 : ℚ), (-723338236656069/890000000000000 : ℚ)]
            pairSlope := ![(328445379605733/492125000000000 : ℚ), (82184770181749/88437500000000 : ℚ), (2981814248479/1738281250000 : ℚ)]
            pairLower := ![(901/2496 : ℚ), (69/146 : ℚ), (347/512 : ℚ)]
            pairUpper := ![(1351/2624 : ℚ), (19/32 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1999992018893/10000000000000 : ℚ),(999996009447/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3630000491589/10000000000000 : ℚ),(363000049159/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(638552437321/10000000000000 : ℚ),(319276218661/5000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(699665859699/2000000000000 : ℚ),(54661395289/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(104099134041/625000000000 : ℚ),(1665586144657/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-27177679775243/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (77514945069463/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27546117663700317/157480000000000000 : ℚ), (-866766239236607/2830000000000000 : ℚ), (-73472488922439/89000000000000 : ℚ)]
            pairSlope := ![(321198583087707/492125000000000 : ℚ), (81136809090133/88437500000000 : ℚ), (749336403993/434570312500 : ℚ)]
            pairLower := ![(901/2496 : ℚ), (69/146 : ℚ), (347/512 : ℚ)]
            pairUpper := ![(1351/2624 : ℚ), (19/32 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1941262841087/10000000000000 : ℚ),(7583057973/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1761703297033/5000000000000 : ℚ),(3523406594067/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4854679509/80000000000 : ℚ),(303417469313/5000000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(161120824409/1000000000000 : ℚ),(1611208244091/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-78650612759973/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (214827485220549/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-68314494572013/305000000000000 : ℚ), (-2681958535254761/6290000000000000 : ℚ), (-4055536208819/5875000000000 : ℚ)]
            pairSlope := ![(7316058907027/9531250000000 : ℚ), (358171711072741/314500000000000 : ℚ), (2849726306427/1835937500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (159/292 : ℚ), (161/256 : ℚ)]
            pairUpper := ![(179/328 : ℚ), (25/38 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(578313329117/2500000000000 : ℚ),(2313253316469/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3978286763343/10000000000000 : ℚ),(248642922709/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1949143462597/10000000000000 : ℚ),(974571731299/5000000000000 : ℚ)⟩, ⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-31519374081731/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (17036293627309/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-203300444348551/915000000000000 : ℚ), (-2691577709880543/6290000000000000 : ℚ), (-328580472691569/470000000000000 : ℚ)]
            pairSlope := ![(861979045273/1143750000000 : ℚ), (1778525549366277/1572500000000000 : ℚ), (2856296025579/1835937500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (159/292 : ℚ), (161/256 : ℚ)]
            pairUpper := ![(179/328 : ℚ), (25/38 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2251383862979/10000000000000 : ℚ),(112569193149/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3871884915297/10000000000000 : ℚ),(1935942457649/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(378201076481/2000000000000 : ℚ),(945502691203/5000000000000 : ℚ)⟩, ⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-92178719403551/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (237404697598089/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4178046376804621/14669500000000000 : ℚ), (-2681958535254761/6290000000000000 : ℚ), (-287820811668367/314000000000000 : ℚ)]
            pairSlope := ![(2042406059238363/2292109375000000 : ℚ), (358171711072741/314500000000000 : ℚ), (353497530193/191650390625 : ℚ)]
            pairLower := ![(2237/4992 : ℚ), (159/292 : ℚ), (739/1024 : ℚ)]
            pairUpper := ![(97/164 : ℚ), (25/38 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(542227761197/2000000000000 : ℚ),(1355569402993/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4396383288853/10000000000000 : ℚ),(2198191644427/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(114487164683/1000000000000 : ℚ),(1144871646831/10000000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(259065820127/625000000000 : ℚ),(4145053122033/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2422173747667/10000000000000 : ℚ),(605543436917/2500000000000 : ℚ)⟩, ⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-37049521149001/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (94410661257297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-83255877221127579/293390000000000000 : ℚ), (-2691577709880543/6290000000000000 : ℚ), (-732446271063287/785000000000000 : ℚ)]
            pairSlope := ![(1007025064226883/1146054687500000 : ℚ), (1778525549366277/1572500000000000 : ℚ), (1424315760851/766601562500 : ℚ)]
            pairLower := ![(2237/4992 : ℚ), (159/292 : ℚ), (739/1024 : ℚ)]
            pairUpper := ![(97/164 : ℚ), (25/38 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(330799295973/1250000000000 : ℚ),(529278873557/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4291393693513/10000000000000 : ℚ),(2145696846757/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(54991602397/500000000000 : ℚ),(1099832047941/10000000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(4078000970771/10000000000000 : ℚ),(1019500242693/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1179700304287/5000000000000 : ℚ),(94376024343/400000000000 : ℚ)⟩, ⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-51791435494523/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (165138077390499/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-232591307589463/1886250000000000 : ℚ), (-1935550663183191/6905000000000000 : ℚ), (-49421375349189/85000000000000 : ℚ)]
            pairSlope := ![(7854802195573/14736328125000 : ℚ), (757342361099961/863125000000000 : ℚ), (929461357919/664062500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (139/304 : ℚ), (37/64 : ℚ)]
            pairUpper := ![(4829/10624 : ℚ), (179/312 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1523277514543/10000000000000 : ℚ),(95204844659/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(764528136067/2500000000000 : ℚ),(3058112544269/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1189697878431/10000000000000 : ℚ),(37178058701/312500000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-20595547688307/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (64974421792423/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-182607348580571/1509000000000000 : ℚ), (-1927635918750243/6905000000000000 : ℚ), (-99798106789221/170000000000000 : ℚ)]
            pairSlope := ![(61049925527279/117890625000000 : ℚ), (37321107274347/43156250000000 : ℚ), (92884624517/66406250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (139/304 : ℚ), (37/64 : ℚ)]
            pairUpper := ![(4829/10624 : ℚ), (179/312 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1471110549163/10000000000000 : ℚ),(367777637291/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1476691404373/5000000000000 : ℚ),(2953382808747/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(571853980731/5000000000000 : ℚ),(1143707961463/10000000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-12584145152077/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (37333907606331/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5256815281693513/31310000000000000 : ℚ), (-1935550663183191/6905000000000000 : ℚ), (-353456086090511/430000000000000 : ℚ)]
            pairSlope := ![(78844042330799/122304687500000 : ℚ), (757342361099961/863125000000000 : ℚ), (1449775822501/839843750000 : ℚ)]
            pairLower := ![(91/256 : ℚ), (139/304 : ℚ), (175/256 : ℚ)]
            pairUpper := ![(2671/5312 : ℚ), (179/312 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(925304790593/5000000000000 : ℚ),(1850609581187/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1728421648441/5000000000000 : ℚ),(3456843296883/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(895147975493/2500000000000 : ℚ),(3580591901973/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(195313710871/1250000000000 : ℚ),(1562509686969/10000000000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-25111612301577/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (73711309965227/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1296971673197797/7827500000000000 : ℚ), (-1927635918750243/6905000000000000 : ℚ), (-89771873061307/107500000000000 : ℚ)]
            pairSlope := ![(3080971330247/4892187500000 : ℚ), (37321107274347/43156250000000 : ℚ), (2915155766489/1679687500000 : ℚ)]
            pairLower := ![(91/256 : ℚ), (139/304 : ℚ), (175/256 : ℚ)]
            pairUpper := ![(2671/5312 : ℚ), (179/312 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224210824121/1250000000000 : ℚ),(1793686592969/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209407130583/625000000000 : ℚ),(3350514089329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(54892720527/156250000000 : ℚ),(3513134113729/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1509709922951/10000000000000 : ℚ),(188713740369/1250000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-75082886944493/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (208639142307729/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52617990017221/238000000000000 : ℚ), (-1990946564241/5000000000000 : ℚ), (-108941660244253/155625000000000 : ℚ)]
            pairSlope := ![(28279348682793/37187500000000 : ℚ), (34085380641/31250000000 : ℚ), (3042775615517/1945312500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (17/32 : ℚ), (895/1408 : ℚ)]
            pairUpper := ![(359/664 : ℚ), (25/39 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(276040025531/1250000000000 : ℚ),(2208320204249/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3863687820513/10000000000000 : ℚ),(1931843910257/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(2942354711897/10000000000000 : ℚ),(1471177355949/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(475161457207/2500000000000 : ℚ),(1900645828829/10000000000000 : ℚ)⟩, ⟨(3009979823517/10000000000000 : ℚ),(1504989911759/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-30063745230257/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (82656633029267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-260909785817827/1190000000000000 : ℚ), (-68347653327233/171250000000000 : ℚ), (-1765699154544031/2490000000000000 : ℚ)]
            pairSlope := ![(27757488104907/37187500000000 : ℚ), (46316446201623/42812500000000 : ℚ), (30504215695613/19453125000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (17/32 : ℚ), (895/1408 : ℚ)]
            pairUpper := ![(359/664 : ℚ), (25/39 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(536852593397/2500000000000 : ℚ),(2147410373589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(939279920787/2500000000000 : ℚ),(3757119683149/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(575288962949/2000000000000 : ℚ),(1438222407373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(921547063671/5000000000000 : ℚ),(1843094127343/10000000000000 : ℚ)⟩, ⟨(2943793584727/10000000000000 : ℚ),(367974198091/1250000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-17379441658709/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (45749372488371/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-16075323084733383/58630000000000000 : ℚ), (-1990946564241/5000000000000 : ℚ), (-308990800934301/334000000000000 : ℚ)]
            pairSlope := ![(99546356983717/114511718750000 : ℚ), (34085380641/31250000000 : ℚ), (1511970187717/815429687500 : ℚ)]
            pairLower := ![(227/512 : ℚ), (17/32 : ℚ), (4093/5632 : ℚ)]
            pairUpper := ![(193/332 : ℚ), (25/39 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1277900121963/5000000000000 : ℚ),(2555800243927/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2118026504091/5000000000000 : ℚ),(4236053008183/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1112348618551/10000000000000 : ℚ),(139043577319/1250000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1055999164659/2500000000000 : ℚ),(4223996658637/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(46234046343/200000000000 : ℚ),(2311702317151/10000000000000 : ℚ)⟩, ⟨(3009979823517/10000000000000 : ℚ),(1504989911759/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-34888574007221/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (90868287394621/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-400125768274533/1465750000000000 : ℚ), (-68347653327233/171250000000000 : ℚ), (-3932210663657673/4175000000000000 : ℚ)]
            pairSlope := ![(98091728273587/114511718750000 : ℚ), (46316446201623/42812500000000 : ℚ), (30464641648507/16308593750000 : ℚ)]
            pairLower := ![(227/512 : ℚ), (17/32 : ℚ), (4093/5632 : ℚ)]
            pairUpper := ![(193/332 : ℚ), (25/39 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1246020500257/5000000000000 : ℚ),(498408200103/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(826075339951/2000000000000 : ℚ),(1032594174939/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(534009175091/5000000000000 : ℚ),(1068018350183/10000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(519639951917/1250000000000 : ℚ),(4157119615337/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2249846401671/10000000000000 : ℚ),(281230800209/1250000000000 : ℚ)⟩, ⟨(2943793584727/10000000000000 : ℚ),(367974198091/1250000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-45787128470719/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (30562077961179/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4643435531451/36250000000000 : ℚ), (-273769780892453/1107500000000000 : ℚ), (-5639374243123/13250000000000 : ℚ)]
          pairSlope := ![(1552910345217/2832031250000 : ℚ), (2818020153879/3460937500000 : ℚ), (9691543443/8281250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (41/96 : ℚ), (31/64 : ℚ)]
          pairUpper := ![(1315/2816 : ℚ), (313/560 : ℚ), (469/640 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1346680249137/10000000000000 : ℚ),(673340124569/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1414911016721/5000000000000 : ℚ),(2829822033443/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(255930103333/2000000000000 : ℚ),(639825258333/5000000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(4319970146259/10000000000000 : ℚ),(215998507313/500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-18166354913473/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (59986990312733/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-18242810624683/145000000000000 : ℚ), (-544097202879397/2215000000000000 : ℚ), (-339825725980681/795000000000000 : ℚ)]
          pairSlope := ![(3020153453801/5664062500000 : ℚ), (886877214993/1107500000000 : ℚ), (2891115056333/2484375000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (41/96 : ℚ), (31/64 : ℚ)]
          pairUpper := ![(1315/2816 : ℚ), (313/560 : ℚ), (469/640 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324399194883/2500000000000 : ℚ),(1297596779533/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2726681377851/10000000000000 : ℚ),(681670344463/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(615922452361/5000000000000 : ℚ),(1231844904723/10000000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(132916963337/312500000000 : ℚ),(850668565357/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-59120158550161/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (35897718359799/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1503738408791991/8185000000000000 : ℚ), (-273769780892453/1107500000000000 : ℚ), (-151018646864817/222500000000000 : ℚ)]
          pairSlope := ![(43833361358941/63945312500000 : ℚ), (2818020153879/3460937500000 : ℚ), (1072353586363/695312500000 : ℚ)]
          pairLower := ![(81/224 : ℚ), (41/96 : ℚ), (157/256 : ℚ)]
          pairUpper := ![(743/1408 : ℚ), (313/560 : ℚ), (263/320 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34776563853/200000000000 : ℚ),(1738828192651/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(830965702773/2500000000000 : ℚ),(3323862811093/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128312774893/2000000000000 : ℚ),(320781937233/5000000000000 : ℚ)⟩, ⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(1335522347391/5000000000000 : ℚ),(2671044694783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1780092740931/10000000000000 : ℚ),(445023185233/2500000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(5888105453871/10000000000000 : ℚ),(368006590867/625000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-23567601592189/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (70793999817123/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-594675157413589/3274000000000000 : ℚ), (-544097202879397/2215000000000000 : ℚ), (-1834970135605627/2670000000000000 : ℚ)]
          pairSlope := ![(85804798872177/127890625000000 : ℚ), (886877214993/1107500000000 : ℚ), (3224096697833/2085937500000 : ℚ)]
          pairLower := ![(81/224 : ℚ), (41/96 : ℚ), (157/256 : ℚ)]
          pairUpper := ![(743/1408 : ℚ), (313/560 : ℚ), (263/320 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(841700056863/5000000000000 : ℚ),(1683400113727/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(804477270649/2500000000000 : ℚ),(3217909082597/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(304874959643/5000000000000 : ℚ),(609749919287/10000000000000 : ℚ)⟩, ⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(2606538472633/10000000000000 : ℚ),(1303269236317/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1724097956587/10000000000000 : ℚ),(431024489147/2500000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(2915317585233/5000000000000 : ℚ),(5830635170467/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-13880967254199/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (198560639607993/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-141929274697/625000000000 : ℚ), (-2060124578875537/5595000000000000 : ℚ), (-549002888668023/1010000000000000 : ℚ)]
            pairSlope := ![(60564790209/78125000000 : ℚ), (145461525505331/139875000000000 : ℚ), (1328717033347/986328125000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (139/272 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(97/176 : ℚ), (22/35 : ℚ), (271/352 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2041318713851/10000000000000 : ℚ),(510329678463/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3677048881629/10000000000000 : ℚ),(367704888163/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(408078701367/2500000000000 : ℚ),(1632314805469/10000000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2001702259591/10000000000000 : ℚ),(250212782449/1250000000000 : ℚ)⟩, ⟨(2854680566017/10000000000000 : ℚ),(1427340283009/5000000000000 : ℚ)⟩, ⟨(246786783881/500000000000 : ℚ),(4935735677621/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-27749772266563/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (78549360710777/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-28729737655747/127500000000000 : ℚ), (-1374658632059661/3730000000000000 : ℚ), (-830520978500101/1515000000000000 : ℚ)]
            pairSlope := ![(1516820512361/1992187500000 : ℚ), (48025959481479/46625000000000 : ℚ), (31834468892017/23671875000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (139/272 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(97/176 : ℚ), (22/35 : ℚ), (271/352 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1982126590467/10000000000000 : ℚ),(495531647617/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3570425486853/10000000000000 : ℚ),(1785212743427/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1578433227347/10000000000000 : ℚ),(394608306837/2500000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1942953615563/10000000000000 : ℚ),(485738403891/2500000000000 : ℚ)⟩, ⟨(278917170167/1000000000000 : ℚ),(2789171701671/10000000000000 : ℚ)⟩, ⟨(4871617987381/10000000000000 : ℚ),(2435808993691/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-84786927146641/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (225233318368503/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25687779088492189/86325000000000000 : ℚ), (-2060124578875537/5595000000000000 : ℚ), (-89033904566863/113000000000000 : ℚ)]
            pairSlope := ![(618037113273283/674414062500000 : ℚ), (145461525505331/139875000000000 : ℚ), (3716906030893/2207031250000 : ℚ)]
            pairLower := ![(4829/10624 : ℚ), (139/272 : ℚ), (341/512 : ℚ)]
            pairUpper := ![(53/88 : ℚ), (22/35 : ℚ), (149/176 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249373315137/1000000000000 : ℚ),(2493733151371/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2085493688597/5000000000000 : ℚ),(834197475439/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1189697878431/10000000000000 : ℚ),(37178058701/312500000000 : ℚ)⟩, ⟨(408078701367/2500000000000 : ℚ),(1632314805469/10000000000000 : ℚ)⟩, ⟨(333739744129/1000000000000 : ℚ),(3337397441291/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(2854680566017/10000000000000 : ℚ),(1427340283009/5000000000000 : ℚ)⟩, ⟨(6378502375657/10000000000000 : ℚ),(3189251187829/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-34025817602977/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (89431828746381/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12807548678999221/43162500000000000 : ℚ), (-1374658632059661/3730000000000000 : ℚ), (-8134767612845017/10170000000000000 : ℚ)]
            pairSlope := ![(1219928339545333/1348828125000000 : ℚ), (48025959481479/46625000000000 : ℚ), (16804429642/9931640625 : ℚ)]
            pairLower := ![(4829/10624 : ℚ), (139/272 : ℚ), (341/512 : ℚ)]
            pairUpper := ![(53/88 : ℚ), (22/35 : ℚ), (149/176 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607603885767/2500000000000 : ℚ),(2430415543069/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(813016624967/2000000000000 : ℚ),(1016270781209/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(571853980731/5000000000000 : ℚ),(1143707961463/10000000000000 : ℚ)⟩, ⟨(1578433227347/10000000000000 : ℚ),(394608306837/2500000000000 : ℚ)⟩, ⟨(1635129499999/5000000000000 : ℚ),(3270258999999/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(278917170167/1000000000000 : ℚ),(2789171701671/10000000000000 : ℚ)⟩, ⟨(3162804921999/5000000000000 : ℚ),(6325609843999/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-67687773390477/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (195453343397799/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-54836670102881/245000000000000 : ℚ), (-1376016799052363/3897500000000000 : ℚ), (-515099225110569/910000000000000 : ℚ)]
            pairSlope := ![(5873841319071/7656250000000 : ℚ), (123268083586677/121796875000000 : ℚ), (15683090650051/11375000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (97/192 : ℚ), (25/44 : ℚ)]
            pairUpper := ![(6/11 : ℚ), (45/73 : ℚ), (31/40 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(248852108053/1250000000000 : ℚ),(79632674577/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1809753179609/5000000000000 : ℚ),(3619506359219/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(316519419593/2000000000000 : ℚ),(791298548983/5000000000000 : ℚ)⟩, ⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩, ⟨(2708333021131/10000000000000 : ℚ),(677083255283/2500000000000 : ℚ)⟩, ⟨(2512375797761/5000000000000 : ℚ),(5024751595523/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-27050696082351/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (77284272505011/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-54396235540063/245000000000000 : ℚ), (-5504656394638871/15590000000000000 : ℚ), (-103969058002981/182000000000000 : ℚ)]
            pairSlope := ![(1153409468409/1531250000000 : ℚ), (243993284454669/243593750000000 : ℚ), (15666244484099/11375000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (97/192 : ℚ), (25/44 : ℚ)]
            pairUpper := ![(6/11 : ℚ), (45/73 : ℚ), (31/40 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1932192577309/10000000000000 : ℚ),(193219257731/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1405168591/4000000000 : ℚ),(3512921477501/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1529480309639/10000000000000 : ℚ),(38237007741/250000000000 : ℚ)⟩, ⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩, ⟨(264360489619/1000000000000 : ℚ),(2643604896191/10000000000000 : ℚ)⟩, ⟨(2480559714281/5000000000000 : ℚ),(4961119428563/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-81044890317617/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (218922220213911/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-998542887603159/3505000000000000 : ℚ), (-1376016799052363/3897500000000000 : ℚ), (-36367319023739/45000000000000 : ℚ)]
            pairSlope := ![(97591587943773/109531250000000 : ℚ), (123268083586677/121796875000000 : ℚ), (16345931154113/9562500000000 : ℚ)]
            pairLower := ![(201/448 : ℚ), (97/192 : ℚ), (119/176 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (45/73 : ℚ), (17/20 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1191836622317/5000000000000 : ℚ),(476734648927/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2027057594573/5000000000000 : ℚ),(4054115189147/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28715654933/250000000000 : ℚ),(1148626197321/10000000000000 : ℚ)⟩, ⟨(316519419593/2000000000000 : ℚ),(791298548983/5000000000000 : ℚ)⟩, ⟨(3476102649147/10000000000000 : ℚ),(869025662287/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(2708333021131/10000000000000 : ℚ),(677083255283/2500000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-32496926591343/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (86853294528979/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-397958389899029/1402000000000000 : ℚ), (-5504656394638871/15590000000000000 : ℚ), (-9233998452469/11250000000000 : ℚ)]
            pairSlope := ![(96236052725967/109531250000000 : ℚ), (243993284454669/243593750000000 : ℚ), (1642939226137/956250000000 : ℚ)]
            pairLower := ![(201/448 : ℚ), (97/192 : ℚ), (119/176 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (45/73 : ℚ), (17/20 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2321209042237/10000000000000 : ℚ),(1160604521119/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(986969256011/2500000000000 : ℚ),(789575404809/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(220701159627/2000000000000 : ℚ),(137938224767/1250000000000 : ℚ)⟩, ⟨(1529480309639/10000000000000 : ℚ),(38237007741/250000000000 : ℚ)⟩, ⟨(3408743378571/10000000000000 : ℚ),(852185844643/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(264360489619/1000000000000 : ℚ),(2643604896191/10000000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (3/4 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 0 (11/16 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (11/16 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-16526384584953/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (221611719505131/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-78451598944266339/326890000000000000 : ℚ), (-34754273627317/113200000000000 : ℚ), (-26580597488779/24000000000000 : ℚ)]
          pairSlope := ![(1028279149063491/1276914062500000 : ℚ), (82184770181749/88437500000000 : ℚ), (583156232029/281250000000 : ℚ)]
          pairLower := ![(511/1248 : ℚ), (69/146 : ℚ), (201/256 : ℚ)]
          pairUpper := ![(2987/5248 : ℚ), (19/32 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151896917141/625000000000 : ℚ),(2430350674257/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(512990091447/1250000000000 : ℚ),(4103920731577/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(224335011649/2500000000000 : ℚ),(897340046597/10000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1091746414207/5000000000000 : ℚ),(436698565683/2000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-33145187252727/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (87951883308223/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3896582803045319/16344500000000000 : ℚ), (-866766239236607/2830000000000000 : ℚ), (-2828159259513/2500000000000 : ℚ)]
          pairSlope := ![(2022199418600517/2553828125000000 : ℚ), (81136809090133/88437500000000 : ℚ), (2558240619/1220703125 : ℚ)]
          pairLower := ![(511/1248 : ℚ), (69/146 : ℚ), (201/256 : ℚ)]
          pairUpper := ![(2987/5248 : ℚ), (19/32 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2367513375193/10000000000000 : ℚ),(1183756687597/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1998906438823/5000000000000 : ℚ),(3997812877647/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(858158217767/10000000000000 : ℚ),(107269777221/1250000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(42456465401/200000000000 : ℚ),(2122823270051/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-99103304511437/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (248482530154989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17807461515692559/56470000000000000 : ℚ), (-34754273627317/113200000000000 : ℚ), (-784017165269/537109375000 : ℚ)]
          pairSlope := ![(420743865144161/441171875000000 : ℚ), (82184770181749/88437500000000 : ℚ), (1321126540269/537109375000 : ℚ)]
          pairLower := ![(381/832 : ℚ), (69/146 : ℚ), (457/512 : ℚ)]
          pairUpper := ![(409/656 : ℚ), (19/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(364350384233/1250000000000 : ℚ),(582960614773/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4601528336203/10000000000000 : ℚ),(1150382084051/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(303462102191/2500000000000 : ℚ),(242769681753/2000000000000 : ℚ)⟩, ⟨(165215141771/1250000000000 : ℚ),(1321721134169/10000000000000 : ℚ)⟩, ⟨(7357746919461/10000000000000 : ℚ),(3678873459731/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1396312319099/5000000000000 : ℚ),(2792624638199/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-39886195209459/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (19789742037593/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-711111192343333/2258800000000000 : ℚ), (-866766239236607/2830000000000000 : ℚ), (-80486147587/53710937500 : ℚ)]
          pairSlope := ![(831517450829793/882343750000000 : ℚ), (81136809090133/88437500000000 : ℚ), (134197085087/53710937500 : ℚ)]
          pairLower := ![(381/832 : ℚ), (69/146 : ℚ), (457/512 : ℚ)]
          pairUpper := ![(409/656 : ℚ), (19/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2849013943531/10000000000000 : ℚ),(712253485883/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4497668644907/10000000000000 : ℚ),(1124417161227/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1167359268427/10000000000000 : ℚ),(291839817107/2500000000000 : ℚ)⟩, ⟨(636553119009/5000000000000 : ℚ),(1273106238019/10000000000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(340928691581/1250000000000 : ℚ),(2727429532649/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-115947847402089/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (54859339654659/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17012250449917129/44588750000000000 : ℚ), (-2493283411989901/5640000000000000 : ℚ), (-92672440132/69580078125 : ℚ)]
          pairSlope := ![(5997467259267939/5573593750000000 : ℚ), (3278828213300971/2820000000000000 : ℚ), (162252518257/69580078125 : ℚ)]
          pairLower := ![(1223/2496 : ℚ), (169/302 : ℚ), (853/1024 : ℚ)]
          pairUpper := ![(53/79 : ℚ), (25/38 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1705115402971/5000000000000 : ℚ),(3410230805943/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2539784243271/5000000000000 : ℚ),(5079568486543/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(72855286371/500000000000 : ℚ),(1457105727421/10000000000000 : ℚ)⟩, ⟨(2085812935481/10000000000000 : ℚ),(1042906467741/5000000000000 : ℚ)⟩, ⟨(6105939561831/10000000000000 : ℚ),(763242445229/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(3403703344839/10000000000000 : ℚ),(85092583621/250000000000 : ℚ)⟩, ⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-46801487501101/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (109546207958143/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-136354149958314587/356710000000000000 : ℚ), (-312970441665061/705000000000000 : ℚ), (-759888679493/556640625000 : ℚ)]
          pairSlope := ![(743444633373273/696699218750000 : ℚ), (814530234336443/705000000000000 : ℚ), (1316529304493/556640625000 : ℚ)]
          pairLower := ![(1223/2496 : ℚ), (169/302 : ℚ), (853/1024 : ℚ)]
          pairUpper := ![(53/79 : ℚ), (25/38 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1671481696467/5000000000000 : ℚ),(668592678587/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2489686544503/5000000000000 : ℚ),(4979373089007/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140604803913/1000000000000 : ℚ),(1406048039131/10000000000000 : ℚ)⟩, ⟨(1013069752947/5000000000000 : ℚ),(405227901179/2000000000000 : ℚ)⟩, ⟨(151260302163/250000000000 : ℚ),(6050412086521/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1668223154097/5000000000000 : ℚ),(667289261639/2000000000000 : ℚ)⟩, ⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-105839579461419/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (258987058885269/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15331072659852193/42425000000000000 : ℚ), (-30006237812657/72500000000000 : ℚ), (-7644331114148591/6530000000000000 : ℚ)]
            pairSlope := ![(1368101664754003/1325781250000000 : ℚ), (40451191700027/36250000000000 : ℚ), (3416137410543/1594238281250 : ℚ)]
            pairLower := ![(731/1472 : ℚ), (159/292 : ℚ), (417/512 : ℚ)]
            pairUpper := ![(209/328 : ℚ), (47/73 : ℚ), (655/704 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3112928807687/10000000000000 : ℚ),(389116100961/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4796056646023/10000000000000 : ℚ),(599507080753/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23607274873/156250000000 : ℚ),(1510865591873/10000000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2961662691293/10000000000000 : ℚ),(1480831345647/5000000000000 : ℚ)⟩, ⟨(3045737665523/10000000000000 : ℚ),(761434416381/2500000000000 : ℚ)⟩, ⟨(2057526033493/2500000000000 : ℚ),(8230104133973/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-42649256881389/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (103257410352437/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6136519146074407/16970000000000000 : ℚ), (-41511640299/100000000000 : ℚ), (-1953944578567623/1632500000000000 : ℚ)]
            pairSlope := ![(67743628305077/66289062500000 : ℚ), (86524666127/78125000000 : ℚ), (2764838548329/1275390625000 : ℚ)]
            pairLower := ![(731/1472 : ℚ), (159/292 : ℚ), (417/512 : ℚ)]
            pairUpper := ![(209/328 : ℚ), (47/73 : ℚ), (655/704 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1523187745763/5000000000000 : ℚ),(3046375491527/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4693518652383/10000000000000 : ℚ),(146672457887/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(364725659119/2500000000000 : ℚ),(1458902636477/10000000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(361958874907/1250000000000 : ℚ),(2895670999257/10000000000000 : ℚ)⟩, ⟨(2979416674483/10000000000000 : ℚ),(744854168621/2500000000000 : ℚ)⟩, ⟨(1640094068647/2000000000000 : ℚ),(2050117585809/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-122970768846843/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (284643201754521/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-75986812569537439/170370000000000000 : ℚ), (-30006237812657/72500000000000 : ℚ), (-172990782683/115966796875 : ℚ)]
            pairSlope := ![(782642412997769/665507812500000 : ℚ), (40451191700027/36250000000000 : ℚ), (288957579558/115966796875 : ℚ)]
            pairLower := ![(1595/2944 : ℚ), (159/292 : ℚ), (929/1024 : ℚ)]
            pairUpper := ![(28/41 : ℚ), (47/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3616787319023/10000000000000 : ℚ),(226049207439/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5271170402861/10000000000000 : ℚ),(2635585201431/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(955634422731/5000000000000 : ℚ),(1911268845463/10000000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(1537667872707/2000000000000 : ℚ),(480521210221/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(892791979657/2500000000000 : ℚ),(3571167918629/10000000000000 : ℚ)⟩, ⟨(3045737665523/10000000000000 : ℚ),(761434416381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-9938064210807/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (113802167187753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19082671523835889/42592500000000000 : ℚ), (-41511640299/100000000000 : ℚ), (-710631660703/463867187500 : ℚ)]
            pairSlope := ![(1556072486433139/1331015625000000 : ℚ), (86524666127/78125000000 : ℚ), (1174498848203/463867187500 : ℚ)]
            pairLower := ![(1595/2944 : ℚ), (159/292 : ℚ), (929/1024 : ℚ)]
            pairUpper := ![(28/41 : ℚ), (47/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(709861729343/2000000000000 : ℚ),(887327161679/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5172825781261/10000000000000 : ℚ),(2586412890631/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(926793392983/5000000000000 : ℚ),(1853586785967/10000000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(7651002303593/10000000000000 : ℚ),(3825501151797/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3503716676139/10000000000000 : ℚ),(175185833807/500000000000 : ℚ)⟩, ⟨(2979416674483/10000000000000 : ℚ),(744854168621/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-75447134034667/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (209275859532717/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1795622601118139/8110000000000000 : ℚ), (-1935550663183191/6905000000000000 : ℚ), (-195095038676521/175000000000000 : ℚ)]
          pairSlope := ![(12116153530457/15839843750000 : ℚ), (757342361099961/863125000000000 : ℚ), (711393396229/341796875000 : ℚ)]
          pairLower := ![(51/128 : ℚ), (139/304 : ℚ), (101/128 : ℚ)]
          pairUpper := ![(5855/10624 : ℚ), (179/312 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2219033353959/10000000000000 : ℚ),(55475833849/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775095776047/2000000000000 : ℚ),(968869720059/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(5274736765713/10000000000000 : ℚ),(2637368382857/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(200145053393/1000000000000 : ℚ),(2001450533931/10000000000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-30212300005633/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (3316652488083/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3562057464831649/16220000000000000 : ℚ), (-1927635918750243/6905000000000000 : ℚ), (-398598302749341/350000000000000 : ℚ)]
          pairSlope := ![(95164703622999/126718750000000 : ℚ), (37321107274347/43156250000000 : ℚ), (2876436271413/1367187500000 : ℚ)]
          pairLower := ![(51/128 : ℚ), (139/304 : ℚ), (101/128 : ℚ)]
          pairUpper := ![(5855/10624 : ℚ), (179/312 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(539505357243/2500000000000 : ℚ),(2158021428973/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471115410239/1250000000000 : ℚ),(3768923281913/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(521262354503/1000000000000 : ℚ),(5212623545031/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(971352376701/5000000000000 : ℚ),(1942704753403/10000000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-89438010899621/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (232935555131253/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-212239802183357/746000000000000 : ℚ), (-1935550663183191/6905000000000000 : ℚ), (-772007204623/527343750000 : ℚ)]
          pairSlope := ![(13019367256927/14570312500000 : ℚ), (757342361099961/863125000000000 : ℚ), (1299350954623/527343750000 : ℚ)]
          pairLower := ![(113/256 : ℚ), (139/304 : ℚ), (229/256 : ℚ)]
          pairUpper := ![(199/332 : ℚ), (179/312 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131526486617/500000000000 : ℚ),(2630529732341/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4313621391319/10000000000000 : ℚ),(107840534783/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(7401298090753/10000000000000 : ℚ),(3700649045377/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1255453074681/5000000000000 : ℚ),(2510906149363/10000000000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-35927856721747/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (92581617596501/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-264350823681859/932500000000000 : ℚ), (-1927635918750243/6905000000000000 : ℚ), (-198143180371/131835937500 : ℚ)]
          pairSlope := ![(12840412770477/14570312500000 : ℚ), (37321107274347/43156250000000 : ℚ), (329979117871/131835937500 : ℚ)]
          pairLower := ![(113/256 : ℚ), (139/304 : ℚ), (229/256 : ℚ)]
          pairUpper := ![(199/332 : ℚ), (179/312 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2566275480123/10000000000000 : ℚ),(641568870031/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(841651069059/2000000000000 : ℚ),(263015959081/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(7360167057031/10000000000000 : ℚ),(920020882129/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(97898541403/400000000000 : ℚ),(611865883769/2500000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-100800609085413/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (251153590928049/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2587496614662937/7870000000000000 : ℚ), (-125094000797501/305000000000000 : ℚ), (-2358798923265453/1930000000000000 : ℚ)]
            pairSlope := ![(7469715834893/7685546875000 : ℚ), (21147592577943/19062500000000 : ℚ), (8292000096347/3769531250000 : ℚ)]
            pairLower := ![(123/256 : ℚ), (113/208 : ℚ), (4701/5632 : ℚ)]
            pairUpper := ![(113/184 : ℚ), (25/39 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(741180949157/2500000000000 : ℚ),(2964723796629/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4650992424593/10000000000000 : ℚ),(2325496212297/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1925487896443/10000000000000 : ℚ),(481371974111/2500000000000 : ℚ)⟩, ⟨(6139380262367/10000000000000 : ℚ),(191855633199/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(26810423567/100000000000 : ℚ),(2681042356701/10000000000000 : ℚ)⟩, ⟨(3009979823517/10000000000000 : ℚ),(1504989911759/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-40582070904491/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (100043814740221/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-516933344332813/1574000000000000 : ℚ), (-31361601137699/76250000000000 : ℚ), (-2413568361168909/1930000000000000 : ℚ)]
            pairSlope := ![(29537655230363/30742187500000 : ℚ), (1678810449303/1525000000000 : ℚ), (3148207737719/1413574218750 : ℚ)]
            pairLower := ![(123/256 : ℚ), (113/208 : ℚ), (4701/5632 : ℚ)]
            pairUpper := ![(113/184 : ℚ), (25/39 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2898719350319/10000000000000 : ℚ),(36233991879/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(909489224911/2000000000000 : ℚ),(1136861531139/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(933816520151/5000000000000 : ℚ),(1867633040303/10000000000000 : ℚ)⟩, ⟨(3042082012997/5000000000000 : ℚ),(1216832805199/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(654118925953/2500000000000 : ℚ),(2616475703813/10000000000000 : ℚ)⟩, ⟨(2943793584727/10000000000000 : ℚ),(367974198091/1250000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-114242457841667/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (54349907985567/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-624540348403059/1585000000000000 : ℚ), (-125094000797501/305000000000000 : ℚ), (-13764921265553/9091796875000 : ℚ)]
            pairSlope := ![(2104508902104/1934814453125 : ℚ), (21147592577943/19062500000000 : ℚ), (22856718140553/9091796875000 : ℚ)]
            pairLower := ![(265/512 : ℚ), (113/208 : ℚ), (10333/11264 : ℚ)]
            pairUpper := ![(15/23 : ℚ), (25/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3360072289459/10000000000000 : ℚ),(168003614473/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39315616309/78125000000 : ℚ),(5032398887553/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(1925487896443/10000000000000 : ℚ),(481371974111/2500000000000 : ℚ)⟩, ⟨(1980529133169/2500000000000 : ℚ),(7922116532677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3153415821089/10000000000000 : ℚ),(315341582109/1000000000000 : ℚ)⟩, ⟨(3009979823517/10000000000000 : ℚ),(1504989911759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-9220093612777/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (21699834037233/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1251856217419903/3170000000000000 : ℚ), (-31361601137699/76250000000000 : ℚ), (-40400001567/25976562500 : ℚ)]
            pairSlope := ![(33397188383481/30957031250000 : ℚ), (1678810449303/1525000000000 : ℚ), (66376564067/25976562500 : ℚ)]
            pairLower := ![(265/512 : ℚ), (113/208 : ℚ), (10333/11264 : ℚ)]
            pairUpper := ![(15/23 : ℚ), (25/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(329289057599/1000000000000 : ℚ),(3292890575991/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4931780463007/10000000000000 : ℚ),(154118139469/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(933816520151/5000000000000 : ℚ),(1867633040303/10000000000000 : ℚ)⟩, ⟨(7888018416049/10000000000000 : ℚ),(157760368321/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(771683869029/2500000000000 : ℚ),(3086735476117/10000000000000 : ℚ)⟩, ⟨(2943793584727/10000000000000 : ℚ),(367974198091/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-98842601933381/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (248070764634687/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-100655331609781741/296390000000000000 : ℚ), (-1835476831781091/4730000000000000 : ℚ), (-1882186470921793/1597000000000000 : ℚ)]
            pairSlope := ![(4594486433453457/4631093750000000 : ℚ), (31680551051199/29562500000000 : ℚ), (838870434589/389892578125 : ℚ)]
            pairLower := ![(1275/2624 : ℚ), (17/32 : ℚ), (2303/2816 : ℚ)]
            pairUpper := ![(413/664 : ℚ), (95/151 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145356767549/500000000000 : ℚ),(2907135350981/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459390304879/1000000000000 : ℚ),(4593903048791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(284908332981/2000000000000 : ℚ),(712270832453/5000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5810125003469/10000000000000 : ℚ),(581012500347/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(693667478631/2500000000000 : ℚ),(110986796581/400000000000 : ℚ)⟩, ⟨(715411612433/2500000000000 : ℚ),(2861646449733/10000000000000 : ℚ)⟩, ⟨(8250475358637/10000000000000 : ℚ),(4125237679319/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-39779329556789/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (98779921711713/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-100605995029474137/296390000000000000 : ℚ), (-1838773885027209/4730000000000000 : ℚ), (-601447321872313/499062500000000 : ℚ)]
            pairSlope := ![(908955253460423/926218750000000 : ℚ), (19628330075447/18476562500000 : ℚ), (27160639422081/12476562500000 : ℚ)]
            pairLower := ![(1275/2624 : ℚ), (17/32 : ℚ), (2303/2816 : ℚ)]
            pairUpper := ![(413/664 : ℚ), (95/151 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1420690341313/5000000000000 : ℚ),(2841380682627/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4489996441441/10000000000000 : ℚ),(2244998220721/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1374049801391/10000000000000 : ℚ),(85878112587/625000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1437998884929/2500000000000 : ℚ),(5751995539717/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(338696287887/1250000000000 : ℚ),(2709570303097/10000000000000 : ℚ)⟩, ⟨(1398051963623/5000000000000 : ℚ),(2796103927247/10000000000000 : ℚ)⟩, ⟨(8221144578087/10000000000000 : ℚ),(1027643072261/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-113533292356951/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (54137238883983/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-16349472396789913/39762000000000000 : ℚ), (-1835476831781091/4730000000000000 : ℚ), (-14983509266707/10019531250000 : ℚ)]
            pairSlope := ![(86770904491339/77660156250000 : ℚ), (31680551051199/29562500000000 : ℚ), (25003040516707/10019531250000 : ℚ)]
            pairLower := ![(2759/5248 : ℚ), (17/32 : ℚ), (5119/5632 : ℚ)]
            pairUpper := ![(55/83 : ℚ), (95/151 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(667842896217/2000000000000 : ℚ),(1669607240543/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(626588413009/1250000000000 : ℚ),(5012707304073/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(881081869127/5000000000000 : ℚ),(352432747651/2000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3863498158331/5000000000000 : ℚ),(7726996316663/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1646032540517/5000000000000 : ℚ),(658413016207/2000000000000 : ℚ)⟩, ⟨(715411612433/2500000000000 : ℚ),(2861646449733/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-9161802909019/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (21612431085509/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5466249873097949/13254000000000000 : ℚ), (-1838773885027209/4730000000000000 : ℚ), (-5129475202589/3339843750000 : ℚ)]
            pairSlope := ![(22968112851343/20709375000000 : ℚ), (19628330075447/18476562500000 : ℚ), (8469318952589/3339843750000 : ℚ)]
            pairLower := ![(2759/5248 : ℚ), (17/32 : ℚ), (5119/5632 : ℚ)]
            pairUpper := ![(55/83 : ℚ), (95/151 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(654414493501/2000000000000 : ℚ),(1636036233753/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4911916155797/10000000000000 : ℚ),(2455958077899/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1706413010839/10000000000000 : ℚ),(42660325271/250000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3845092870101/5000000000000 : ℚ),(7690185740203/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806255426641/2500000000000 : ℚ),(645004341313/2000000000000 : ℚ)⟩, ⟨(1398051963623/5000000000000 : ℚ),(2796103927247/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 0 cell1100Proof cell1101Proof

private def cell111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-77748010339191/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (213271891320681/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1346863996352307/5114000000000000 : ℚ), (-3005077216495499/11910000000000000 : ℚ), (-4706368229945149/4695000000000000 : ℚ)]
            pairSlope := ![(85253253151473/99882812500000 : ℚ), (122582954640713/148875000000000 : ℚ), (7163596249799/3667968750000 : ℚ)]
            pairLower := ![(1127/2656 : ℚ), (59/136 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(1657/2816 : ℚ), (313/560 : ℚ), (5119/5632 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457341237289/2000000000000 : ℚ),(1143353093223/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3949479468901/10000000000000 : ℚ),(1974739734451/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(247012420343/2500000000000 : ℚ),(988049681373/10000000000000 : ℚ)⟩, ⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2388705538187/10000000000000 : ℚ),(597176384547/2500000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(3863498158331/5000000000000 : ℚ),(7726996316663/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-31150995329283/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (16909316858071/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-33505758111133061/127850000000000000 : ℚ), (-248931598180547/992500000000000 : ℚ), (-4798758134246321/4695000000000000 : ℚ)]
            pairSlope := ![(419860301683713/499414062500000 : ℚ), (5024798039471/6203125000000 : ℚ), (36140771139671/18339843750000 : ℚ)]
            pairLower := ![(1127/2656 : ℚ), (59/136 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(1657/2816 : ℚ), (313/560 : ℚ), (5119/5632 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2225071094947/10000000000000 : ℚ),(556267773737/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(960756639663/2500000000000 : ℚ),(3843026558653/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(473296811849/5000000000000 : ℚ),(946593623699/10000000000000 : ℚ)⟩, ⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2326200310501/10000000000000 : ℚ),(1163100155251/5000000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(3845092870101/5000000000000 : ℚ),(7690185740203/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-102156195899557/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (253274941362951/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-16734217230942739/43995000000000000 : ℚ), (-2060124578875537/5595000000000000 : ℚ), (-93239246320053/85625000000000 : ℚ)]
            pairSlope := ![(1467243522049657/1374843750000000 : ℚ), (145461525505331/139875000000000 : ℚ), (10984192478369/5351562500000 : ℚ)]
            pairLower := ![(2671/5312 : ℚ), (139/272 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(115/176 : ℚ), (22/35 : ℚ), (325/352 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751148499261/2500000000000 : ℚ),(600918799409/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2345138345953/5000000000000 : ℚ),(4690276691907/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(195313710871/1250000000000 : ℚ),(1562509686969/10000000000000 : ℚ)⟩, ⟨(408078701367/2500000000000 : ℚ),(1632314805469/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3169567213857/10000000000000 : ℚ),(1584783606929/5000000000000 : ℚ)⟩, ⟨(2854680566017/10000000000000 : ℚ),(1427340283009/5000000000000 : ℚ)⟩, ⟨(1612314942459/2000000000000 : ℚ),(1007696839037/1250000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-41138002238939/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (100913788574093/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11174594742056933/29330000000000000 : ℚ), (-1374658632059661/3730000000000000 : ℚ), (-1523347526865453/1370000000000000 : ℚ)]
            pairSlope := ![(484842245422777/458281250000000 : ℚ), (48025959481479/46625000000000 : ℚ), (5549468298649/2675781250000 : ℚ)]
            pairLower := ![(2671/5312 : ℚ), (139/272 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(115/176 : ℚ), (22/35 : ℚ), (325/352 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2938428731351/10000000000000 : ℚ),(367303591419/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4586990389731/10000000000000 : ℚ),(1146747597433/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1509709922951/10000000000000 : ℚ),(188713740369/1250000000000 : ℚ)⟩, ⟨(1578433227347/10000000000000 : ℚ),(394608306837/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1551419439169/5000000000000 : ℚ),(3102838878339/10000000000000 : ℚ)⟩, ⟨(278917170167/1000000000000 : ℚ),(2789171701671/10000000000000 : ℚ)⟩, ⟨(802947070833/1000000000000 : ℚ),(8029470708331/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-97253817618693/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (49110522584463/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-250241913565897/705000000000000 : ℚ), (-3005077216495499/11910000000000000 : ℚ), (-607211828307/429687500000 : ℚ)]
            pairSlope := ![(2261539531339/2203125000000 : ℚ), (122582954640713/148875000000000 : ℚ), (1036899328307/429687500000 : ℚ)]
            pairLower := ![(2551/5312 : ℚ), (59/136 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(457/704 : ℚ), (313/560 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(715101600137/2500000000000 : ℚ),(2860406400549/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(568408826209/1250000000000 : ℚ),(4547270609673/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(276026929719/2000000000000 : ℚ),(345033662149/2500000000000 : ℚ)⟩, ⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622812838139/2000000000000 : ℚ),(389258023837/1250000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-39128177856821/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (97747875695767/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-35051320517733409/98700000000000000 : ℚ), (-248931598180547/992500000000000 : ℚ), (-93450499313/64453125000 : ℚ)]
            pairSlope := ![(1567685733625517/1542187500000000 : ℚ), (5024798039471/6203125000000 : ℚ), (157903624313/64453125000 : ℚ)]
            pairLower := ![(2551/5312 : ℚ), (59/136 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(457/704 : ℚ), (313/560 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1397434923457/5000000000000 : ℚ),(558973969383/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2221542629449/5000000000000 : ℚ),(4443085258899/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1330436278251/10000000000000 : ℚ),(332609069563/2500000000000 : ℚ)⟩, ⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(76187679509/250000000000 : ℚ),(3047507180361/10000000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-121611036294481/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (282657424783959/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14233477355495779/29885000000000000 : ℚ), (-2060124578875537/5595000000000000 : ℚ), (-201948663007/139160156250 : ℚ)]
            pairSlope := ![(573127043183717/466953125000000 : ℚ), (145461525505331/139875000000000 : ℚ), (341108819257/139160156250 : ℚ)]
            pairLower := ![(5855/10624 : ℚ), (139/272 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (22/35 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(357679518513/1000000000000 : ℚ),(3576795185131/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2617198377629/5000000000000 : ℚ),(5234396755259/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(200145053393/1000000000000 : ℚ),(2001450533931/10000000000000 : ℚ)⟩, ⟨(408078701367/2500000000000 : ℚ),(1632314805469/10000000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3884671924457/10000000000000 : ℚ),(1942335962229/5000000000000 : ℚ)⟩, ⟨(2854680566017/10000000000000 : ℚ),(1427340283009/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-49130759702497/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (112984974155911/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14315831894944467/29885000000000000 : ℚ), (-1374658632059661/3730000000000000 : ℚ), (-82918624753/55664062500 : ℚ)]
            pairSlope := ![(570484447204309/466953125000000 : ℚ), (48025959481479/46625000000000 : ℚ), (138582687253/55664062500 : ℚ)]
            pairLower := ![(5855/10624 : ℚ), (139/272 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (22/35 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(877334994687/2500000000000 : ℚ),(3509339978749/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102713612869/200000000000 : ℚ),(5135680643451/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(971352376701/5000000000000 : ℚ),(1942704753403/10000000000000 : ℚ)⟩, ⟨(1578433227347/10000000000000 : ℚ),(394608306837/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3817242915081/10000000000000 : ℚ),(1908621457541/5000000000000 : ℚ)⟩, ⟨(278917170167/1000000000000 : ℚ),(2789171701671/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-71662527252173/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (202603301090181/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-233156416281823/970000000000000 : ℚ), (-980944681968311/4115000000000000 : ℚ), (-262518170473743/257500000000000 : ℚ)]
            pairSlope := ![(12209027363533/15156250000000 : ℚ), (20410387990263/25718750000000 : ℚ), (1587262359461/804687500000 : ℚ)]
            pairLower := ![(23/56 : ℚ), (41/96 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(25/44 : ℚ), (159/292 : ℚ), (583/640 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(263465173721/1250000000000 : ℚ),(2107721389769/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3751912983151/10000000000000 : ℚ),(234494561447/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(7773545914917/10000000000000 : ℚ),(3886772957459/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-28669443359603/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (641569112833/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-46322741071407/194000000000000 : ℚ), (-487024146182511/2057500000000000 : ℚ), (-1071001255270977/1030000000000000 : ℚ)]
            pairSlope := ![(48020137592889/60625000000000 : ℚ), (40114580261811/51437500000000 : ℚ), (801008057791/402343750000 : ℚ)]
            pairLower := ![(23/56 : ℚ), (41/96 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(25/44 : ℚ), (159/292 : ℚ), (583/640 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2047817382827/10000000000000 : ℚ),(511954345707/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3645279050187/10000000000000 : ℚ),(911319762547/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(1934343532761/2500000000000 : ℚ),(1547474826209/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-95950779367087/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (243475964007903/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-318135340771491/895000000000000 : ℚ), (-1376016799052363/3897500000000000 : ℚ), (-85579540800941/77500000000000 : ℚ)]
            pairSlope := ![(114374715311087/111875000000000 : ℚ), (123268083586677/121796875000000 : ℚ), (16039854979621/7750000000000 : ℚ)]
            pairLower := ![(55/112 : ℚ), (97/192 : ℚ), (69/88 : ℚ)]
            pairUpper := ![(7/11 : ℚ), (45/73 : ℚ), (37/40 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2822081746089/10000000000000 : ℚ),(282208174609/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2254407074147/5000000000000 : ℚ),(901762829659/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩, ⟨(316519419593/2000000000000 : ℚ),(791298548983/5000000000000 : ℚ)⟩, ⟨(2074193751/4000000000 : ℚ),(5185484377501/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(2708333021131/10000000000000 : ℚ),(677083255283/2500000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-38594283978513/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (96897010399893/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-79564858054571/223750000000000 : ℚ), (-5504656394638871/15590000000000000 : ℚ), (-43704578050469/38750000000000 : ℚ)]
            pairSlope := ![(56619852046989/55937500000000 : ℚ), (243993284454669/243593750000000 : ℚ), (16211242536467/7750000000000 : ℚ)]
            pairLower := ![(55/112 : ℚ), (97/192 : ℚ), (69/88 : ℚ)]
            pairUpper := ![(7/11 : ℚ), (45/73 : ℚ), (37/40 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689183642473/2500000000000 : ℚ),(2756734569893/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4404409563631/10000000000000 : ℚ),(275275597727/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(1529480309639/10000000000000 : ℚ),(38237007741/250000000000 : ℚ)⟩, ⟨(2561401476011/5000000000000 : ℚ),(5122802952023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(264360489619/1000000000000 : ℚ),(2643604896191/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-88018210556303/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (230600429494623/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-126441228969851/400000000000000 : ℚ), (-980944681968311/4115000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
            pairSlope := ![(11929750993699/12500000000000 : ℚ), (20410387990263/25718750000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (41/96 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(219/352 : ℚ), (159/292 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2588770898713/10000000000000 : ℚ),(1294385449357/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2135189161987/5000000000000 : ℚ),(170815132959/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1388365851081/5000000000000 : ℚ),(2776731702163/10000000000000 : ℚ)⟩, ⟨(3099977341/16000000000 : ℚ),(968742919063/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-35347037193437/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (91626352034921/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1262333720356519/4000000000000000 : ℚ), (-487024146182511/2057500000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
            pairSlope := ![(117884947013911/125000000000000 : ℚ), (40114580261811/51437500000000 : ℚ), (1536683753763/625000000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (41/96 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(219/352 : ℚ), (159/292 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1262394185479/5000000000000 : ℚ),(2524788370959/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(832966836681/2000000000000 : ℚ),(2082417091703/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2711621016391/10000000000000 : ℚ),(338952627049/1250000000000 : ℚ)⟩, ⟨(1879486672211/10000000000000 : ℚ),(469871668053/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-112474751727059/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (269094396350727/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-637551500938721/1462000000000000 : ℚ), (-1376016799052363/3897500000000000 : ℚ), (-17320128574447/11875000000000 : ℚ)]
            pairSlope := ![(26523084524321/22843750000000 : ℚ), (123268083586677/121796875000000 : ℚ), (29195128574447/11875000000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (97/192 : ℚ), (157/176 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (45/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3308080933147/10000000000000 : ℚ),(827020233287/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99664591241/200000000000 : ℚ),(4983229562051/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(316519419593/2000000000000 : ℚ),(791298548983/5000000000000 : ℚ)⟩, ⟨(3672948701161/5000000000000 : ℚ),(7345897402323/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111110520717/312500000000 : ℚ),(711107332589/2000000000000 : ℚ)⟩, ⟨(2708333021131/10000000000000 : ℚ),(677083255283/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-45374037268459/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (107408051149663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3200968800892881/7310000000000000 : ℚ), (-5504656394638871/15590000000000000 : ℚ), (-935808580309/625000000000 : ℚ)]
            pairSlope := ![(32947107886847/28554687500000 : ℚ), (243993284454669/243593750000000 : ℚ), (1560808580309/625000000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (97/192 : ℚ), (157/176 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (45/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3241002662031/10000000000000 : ℚ),(202562666377/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2441092071583/5000000000000 : ℚ),(4882184143167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(1529480309639/10000000000000 : ℚ),(38237007741/250000000000 : ℚ)⟩, ⟨(3652028953369/5000000000000 : ℚ),(7304057906739/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(872024323247/2500000000000 : ℚ),(3488097292989/10000000000000 : ℚ)⟩, ⟨(264360489619/1000000000000 : ℚ),(2643604896191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![5/8,1/2,1/8,0] : Fin 4 → ℝ) i) ((![3/4,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![5/8,1/2,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![5/8,1/2,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart038
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![5/8,1/2,1/8,0] : Fin 4 → ℝ) i) ((![3/4,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart038.checkedPacket

#print axioms solution
