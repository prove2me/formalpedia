-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_002_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:30:15.607416+00:00
-- url     : https://prove2.me/submissions/d46f51b6-743f-4ec9-a6a3-6a5a65167460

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
namespace HlawkaHalfEta19FacesFirstPart001
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-8036287691343/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (140747793699591/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(730605132359647/13415000000000000 : ℚ), (-45702387298293661/198550000000000000 : ℚ), (-3140375161875459/5245000000000000 : ℚ)]
          pairSlope := ![(-166733769471157/838437500000000 : ℚ), (1262984284336131/1551171875000000 : ℚ), (123360756808599/81953125000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (43/119 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(779/3808 : ℚ), (401/648 : ℚ), (2345/2592 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1181807013431/10000000000000 : ℚ),(147725876679/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1303220312033/5000000000000 : ℚ),(2606440624067/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(68903201739/5000000000000 : ℚ),(137806403479/10000000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(7630819741797/10000000000000 : ℚ),(3815409870899/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-3180749962017/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (11023650832931/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(700180076157887/13415000000000000 : ℚ), (-1195012518474241/5225000000000000 : ℚ), (-635428369649423/1049000000000000 : ℚ)]
          pairSlope := ![(-80873225300819/419218750000000 : ℚ), (523382407234911/653125000000000 : ℚ), (123650492594409/81953125000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (43/119 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(779/3808 : ℚ), (401/648 : ℚ), (2345/2592 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113598212929/1000000000000 : ℚ),(1135982129291/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1252687594651/5000000000000 : ℚ),(2505375189303/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(127295023151/10000000000000 : ℚ),(7955938947/625000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(7592706058909/10000000000000 : ℚ),(759270605891/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-73303847638071/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (205512718851333/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(891051266308491/23110000000000000 : ℚ), (-15234208571433/38000000000000 : ℚ), (-266063637749877/345200000000000 : ℚ)]
          pairSlope := ![(72772306801789/722187500000000 : ℚ), (487997279278551/435100000000000 : ℚ), (461253572668989/269687500000000 : ℚ)]
          pairLower := ![(-7/32 : ℚ), (229/476 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(739/1904 : ℚ), (229/324 : ℚ), (1201/1296 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(431199103753/2000000000000 : ℚ),(1077997759383/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3805791089839/10000000000000 : ℚ),(47572388623/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(388337418309/5000000000000 : ℚ),(776674836619/10000000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(32568113821/40000000000 : ℚ),(8142028455251/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-29338373620161/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (16276377986913/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(168657687413001/4622000000000000 : ℚ), (-7640566312931/19000000000000 : ℚ), (-6755240370878699/8630000000000000 : ℚ)]
          pairSlope := ![(1748465979337/18054687500000 : ℚ), (12115210373013951/10877500000000000 : ℚ), (463848618030201/269687500000000 : ℚ)]
          pairLower := ![(-7/32 : ℚ), (229/476 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(739/1904 : ℚ), (229/324 : ℚ), (1201/1296 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(523899528931/2500000000000 : ℚ),(83823924629/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3699176815207/10000000000000 : ℚ),(462397101901/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(370389028557/5000000000000 : ℚ),(148155611423/2000000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(202777388119/250000000000 : ℚ),(8111095524761/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/4 : ℚ)
      (.split 2 (-5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-85756989278897/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (226852412517801/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1900203064177/46250000000000 : ℚ), (-91070941203651687/290890000000000000 : ℚ), (-192908311322609/148750000000000 : ℚ)]
            pairSlope := ![(25755552453/370000000000 : ℚ), (8619160437186129/9090312500000000 : ℚ), (341658311322609/148750000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (129/281 : ℚ), (529/648 : ℚ)]
            pairUpper := ![(11/30 : ℚ), (401/648 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1261132195277/5000000000000 : ℚ),(504452878111/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4200970602181/10000000000000 : ℚ),(2100485301091/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(578199615651/1000000000000 : ℚ),(5781996156511/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-34422363982577/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (18018737863247/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3590963765393/92500000000000 : ℚ), (-71018651333503/227257812500000 : ℚ), (-14116833602797/10625000000000 : ℚ)]
            pairSlope := ![(1237586580819/18500000000000 : ℚ), (8515401630236019/9090312500000000 : ℚ), (24741833602797/10625000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (129/281 : ℚ), (529/648 : ℚ)]
            pairUpper := ![(11/30 : ℚ), (401/648 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(614685071117/2500000000000 : ℚ),(2458740284469/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63986995253/156250000000 : ℚ),(4095167696193/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(5723633698281/10000000000000 : ℚ),(2861816849141/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-121491413207761/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (282482332620471/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(32217266436659/6595000000000000 : ℚ), (-32571972464160181/66595000000000000 : ℚ), (-165532147412279/120859375000000 : ℚ)]
            pairSlope := ![(64259322881793/206093750000000 : ℚ), (10375266238076277/8324375000000000 : ℚ), (286391522412279/120859375000000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (315/562 : ℚ), (8821/10368 : ℚ)]
            pairUpper := ![(20/39 : ℚ), (229/324 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71465537181/200000000000 : ℚ),(3573276859051/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2615577153893/5000000000000 : ℚ),(5231154307787/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(161607554811/250000000000 : ℚ),(6464302192441/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-9816307513031/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (112912927774647/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3114607789317/659500000000000 : ℚ), (-16387671123789999/33297500000000000 : ℚ), (-6528675740917/4648437500000 : ℚ)]
            pairSlope := ![(62149841050713/206093750000000 : ℚ), (41327414661333573/33297500000000000 : ℚ), (11177113240917/4648437500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (315/562 : ℚ), (8821/10368 : ℚ)]
            pairUpper := ![(20/39 : ℚ), (229/324 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(701164822359/2000000000000 : ℚ),(876456027949/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2566202903969/5000000000000 : ℚ),(5132405807939/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(6412284638717/10000000000000 : ℚ),(3206142319359/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-76685114200431/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (211431435781167/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(763968676764951/35006000000000000 : ℚ), (-26621959099931747/133190000000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
            pairSlope := ![(2125734487572423/8751500000000000 : ℚ), (9727614541063503/13319000000000000 : ℚ), (1350244701001/625000000000 : ℚ)]
            pairLower := ![(-11/130 : ℚ), (43/119 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(229/476 : ℚ), (315/562 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451088907061/2000000000000 : ℚ),(1127722267653/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(391539695891/1000000000000 : ℚ),(3915396958911/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1270905323/1000000000000 : ℚ),(12709053231/10000000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-30717297571041/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (83795615944447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3667441536614493/175030000000000000 : ℚ), (-13184310567483723/66595000000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
            pairSlope := ![(1025473949805851/4375750000000000 : ℚ), (5962742631915097/8324375000000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
            pairLower := ![(-11/130 : ℚ), (43/119 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(229/476 : ℚ), (315/562 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548523170911/2500000000000 : ℚ),(438818536729/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1904445816919/5000000000000 : ℚ),(3808891633839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5616369467/5000000000000 : ℚ),(2246547787/2000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-112436782969653/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (269037197367993/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2675552146842377/45895000000000000 : ℚ), (-88429905794606087/241870000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(74241858653683/143421875000000 : ℚ), (63383185298229937/60467500000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(19/160 : ℚ), (229/476 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(143/238 : ℚ), (186/281 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(826741051247/2500000000000 : ℚ),(3306964204989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4982170321629/10000000000000 : ℚ),(498217032163/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1269318941/400000000000 : ℚ),(15866486763/5000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-45358436487599/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (4295381958549/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1311020639648139/22947500000000000 : ℚ), (-1106599345313869/3023375000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(36223181977871/71710937500000 : ℚ), (62807964549192177/60467500000000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(19/160 : ℚ), (229/476 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(143/238 : ℚ), (186/281 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3239888320541/10000000000000 : ℚ),(1619944160271/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4881115861987/10000000000000 : ℚ),(1220278965497/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28526103283/10000000000000 : ℚ),(7131525821/2500000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-1597065713271/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (50887357862517/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5537222081840061/291002000000000000 : ℚ), (0 : ℚ), (-7679477388088539/47770000000000000 : ℚ)]
          pairSlope := ![(-477582861826791/5683632812500000 : ℚ), (8251520742003/28625000000000 : ℚ), (11499883377741/14928125000000 : ℚ)]
          pairLower := ![(-38/119 : ℚ), (0 : ℚ), (19/81 : ℚ)]
          pairUpper := ![(395/2592 : ℚ), (229/476 : ℚ), (89/128 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234862604891/10000000000000 : ℚ),(58715651223/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188471695787/2000000000000 : ℚ),(117794809867/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(114651284249/2500000000000 : ℚ),(458605136997/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(49850002023/2500000000000 : ℚ),(199400008093/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15557423511/2500000000000 : ℚ),(12445938809/2000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-3067409763653/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (19340545084817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(12969950606365383/727505000000000000 : ℚ), (0 : ℚ), (-475990650106499/2985625000000000 : ℚ)]
          pairSlope := ![(-3629271052548603/45469062500000000 : ℚ), (159101918980319/572500000000000 : ℚ), (283159248681843/373203125000000 : ℚ)]
          pairLower := ![(-38/119 : ℚ), (0 : ℚ), (19/81 : ℚ)]
          pairUpper := ![(395/2592 : ℚ), (229/476 : ℚ), (89/128 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109550348701/5000000000000 : ℚ),(219100697403/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(879115685673/10000000000000 : ℚ),(439557842837/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(433162395557/10000000000000 : ℚ),(216581197779/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(37091004611/2000000000000 : ℚ),(11590938941/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1416073447/250000000000 : ℚ),(56642937881/10000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-22426793812881/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (97495073851671/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1028933643113943/58737500000000000 : ℚ), (0 : ℚ), (-2612391283283987/6410000000000000 : ℚ)]
          pairSlope := ![(143296381666809/1835546875000000 : ℚ), (8251520742003/28625000000000 : ℚ), (59653392054759/50078125000000 : ℚ)]
          pairLower := ![(-71/476 : ℚ), (0 : ℚ), (23/54 : ℚ)]
          pairUpper := ![(133/432 : ℚ), (229/476 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65961158273/1000000000000 : ℚ),(659611582731/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(902732165293/5000000000000 : ℚ),(1805464330587/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(249541059339/2500000000000 : ℚ),(998164237357/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(415521322187/10000000000000 : ℚ),(103880330547/2500000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-8781147595217/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (37769963193523/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3849119661143557/234950000000000000 : ℚ), (0 : ℚ), (-1312402935516357/3205000000000000 : ℚ)]
          pairSlope := ![(1087126353859707/14684375000000000 : ℚ), (159101918980319/572500000000000 : ℚ), (4751265437919/4006250000000 : ℚ)]
          pairLower := ![(-71/476 : ℚ), (0 : ℚ), (23/54 : ℚ)]
          pairUpper := ![(133/432 : ℚ), (229/476 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156806207057/2500000000000 : ℚ),(627224828229/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429204127199/2500000000000 : ℚ),(1716816508797/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(191292835729/2000000000000 : ℚ),(478232089323/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(391752438917/10000000000000 : ℚ),(195876219459/5000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-46752407443909/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (30966183531909/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2820996775775759/180444000000000000 : ℚ), (-85428061928033/380000000000000 : ℚ), (-9690687986842879/18550000000000000 : ℚ)]
          pairSlope := ![(2321762960915027/11277750000000000 : ℚ), (30201676071441/38000000000000 : ℚ), (396590956439481/289843750000000 : ℚ)]
          pairLower := ![(-137/1904 : ℚ), (11/30 : ℚ), (2519/5184 : ℚ)]
          pairUpper := ![(1951/4496 : ℚ), (143/238 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(343767701793/2500000000000 : ℚ),(1375070807173/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2867239215917/10000000000000 : ℚ),(1433619607959/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4102180697/5000000000000 : ℚ),(1640872279/2000000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(1424690641487/10000000000000 : ℚ),(89043165093/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1049696164789/10000000000000 : ℚ),(104969616479/1000000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-18556503781533/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (12160730421543/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4492000503539083/300740000000000000 : ℚ), (-84823807440967/380000000000000 : ℚ), (-1955372939467019/3710000000000000 : ℚ)]
          pairSlope := ![(3713915729995961/18796250000000000 : ℚ), (326690391473817/418000000000000 : ℚ), (79270018604433/57968750000000 : ℚ)]
          pairLower := ![(-137/1904 : ℚ), (11/30 : ℚ), (2519/5184 : ℚ)]
          pairUpper := ![(1951/4496 : ℚ), (143/238 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(662732277911/5000000000000 : ℚ),(1325464555823/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(690950592133/2500000000000 : ℚ),(2763802368533/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7192791369/10000000000000 : ℚ),(719279137/1000000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(1374196158787/10000000000000 : ℚ),(343549039697/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(25169533569/250000000000 : ℚ),(1006781342761/10000000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-23392936664157/200000000000000 : ℚ), (-17/10 : ℚ), (-23335637432341/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (100118871964377/200000000000000 : ℚ), (27/10 : ℚ), (99964395496611/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3456324957511333/692380000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (-2471203311644473/8432500000000000 : ℚ)]
            pairSlope := ![(6572010592165491/43273750000000000 : ℚ), (60016664527131/126875000000000 : ℚ), (127342550403657/131757812500000 : ℚ)]
            pairLower := ![(-145/4496 : ℚ), (3/16 : ℚ), (245/648 : ℚ)]
            pairUpper := ![(451/1296 : ℚ), (20/39 : ℚ), (2431/3456 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34317113871/500000000000 : ℚ),(686342277421/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(74162127381/400000000000 : ℚ),(927026592263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462798127299/2500000000000 : ℚ),(1851192509197/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(751887/8000000000 : ℚ),(939858751/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(144719118191/2000000000000 : ℚ),(180898897739/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(144604952653/2500000000000 : ℚ),(578419810613/10000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(3867856094749/10000000000000 : ℚ),(15471424379/40000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-1833319008071/16000000000000 : ℚ), (-7/4 : ℚ), (-9143726882987/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (38816739298601/80000000000000 : ℚ), (11/4 : ℚ), (38755087649003/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6544601806773909/1384760000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (-4935468196531059/16865000000000000 : ℚ)]
            pairSlope := ![(498822539127309/3461900000000000 : ℚ), (3640454790219/7929687500000 : ℚ), (252004423606011/263515625000000 : ℚ)]
            pairLower := ![(-145/4496 : ℚ), (3/16 : ℚ), (245/648 : ℚ)]
            pairUpper := ![(451/1296 : ℚ), (20/39 : ℚ), (2431/3456 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(653123348783/10000000000000 : ℚ),(40820209299/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(352879448169/2000000000000 : ℚ),(882198620423/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110099680821/625000000000 : ℚ),(1761594893137/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(791570633/10000000000000 : ℚ),(395785317/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(689247922673/10000000000000 : ℚ),(344623961337/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(274341646179/5000000000000 : ℚ),(548683292359/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(950103411551/2500000000000 : ℚ),(760082729241/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-8982679923817/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (150967850383161/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-65542467266546641/1707530000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (-7631312362695557/13930000000000000 : ℚ)]
            pairSlope := ![(1903556649228471/5336031250000000 : ℚ), (60016664527131/126875000000000 : ℚ), (298291725276057/217656250000000 : ℚ)]
            pairLower := ![(2085/17984 : ℚ), (3/16 : ℚ), (461/864 : ℚ)]
            pairUpper := ![(101/216 : ℚ), (20/39 : ℚ), (4159/5184 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165122792717/1250000000000 : ℚ),(1320982341737/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2795700933021/10000000000000 : ℚ),(1397850466511/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(29743588677/10000000000000 : ℚ),(14871794339/5000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(229253200233/1250000000000 : ℚ),(366805120373/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(642114660171/5000000000000 : ℚ),(1284229320343/10000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(5516639494161/10000000000000 : ℚ),(2758319747081/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-17813340231649/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (59242545020791/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3343998172448677/89870000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (-3850004130737223/6965000000000000 : ℚ)]
            pairSlope := ![(483023839917087/1404218750000000 : ℚ), (3640454790219/7929687500000 : ℚ), (297990098592561/217656250000000 : ℚ)]
            pairLower := ![(2085/17984 : ℚ), (3/16 : ℚ), (461/864 : ℚ)]
            pairUpper := ![(101/216 : ℚ), (20/39 : ℚ), (4159/5184 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(318095361279/2500000000000 : ℚ),(1272381445117/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(269284295549/1000000000000 : ℚ),(2692842955491/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26705723913/10000000000000 : ℚ),(13352861957/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1777316419199/10000000000000 : ℚ),(555411381/3125000000 : ℚ)⟩]
            upperPowers := ![⟨(154541803179/1250000000000 : ℚ),(1236334425433/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(34101290783/62500000000 : ℚ),(5456206525281/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-68242441630351/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (196460261728947/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-586434605276761/72160000000000000 : ℚ), (-833968849231977/9674800000000000 : ℚ), (-32958351151193/32031250000000 : ℚ)]
          pairSlope := ![(70039408825985711/180400000000000000 : ℚ), (5652967659564771/12093500000000000 : ℚ), (64989601151193/32031250000000 : ℚ)]
          pairLower := ![(5/238 : ℚ), (43/195 : ℚ), (443/648 : ℚ)]
          pairUpper := ![(315/562 : ℚ), (229/476 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(401426127237/2000000000000 : ℚ),(1003565318093/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181907649749/500000000000 : ℚ),(3638152994981/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18464657/625000000000 : ℚ),(295434513/10000000000000 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩, ⟨(28650191683/80000000000 : ℚ),(447659245047/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-27276485357111/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (77694159595569/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-114005709328821/14432000000000000 : ℚ), (-20378169325779443/241870000000000000 : ℚ), (-269130926986909/256250000000000 : ℚ)]
          pairSlope := ![(68042530917499327/180400000000000000 : ℚ), (2739388761635253/6046750000000000 : ℚ), (525380926986909/256250000000000 : ℚ)]
          pairLower := ![(5/238 : ℚ), (43/195 : ℚ), (443/648 : ℚ)]
          pairUpper := ![(315/562 : ℚ), (229/476 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1948320382649/10000000000000 : ℚ),(38966407653/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3531552708889/10000000000000 : ℚ),(353155270889/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(60886483/2500000000000 : ℚ),(243545933/10000000000000 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩, ⟨(351381571621/1000000000000 : ℚ),(3513815716211/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-103819217171559/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (255863207403297/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-24835397014595857/195755600000000000 : ℚ), (-85428061928033/380000000000000 : ℚ), (-5820569307737/5078125000000 : ℚ)]
          pairSlope := ![(26287155885588129/38233515625000000 : ℚ), (30201676071441/38000000000000 : ℚ), (10898694307737/5078125000000 : ℚ)]
          pairLower := ![(779/3808 : ℚ), (11/30 : ℚ), (7703/10368 : ℚ)]
          pairUpper := ![(186/281 : ℚ), (143/238 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3053506387397/10000000000000 : ℚ),(1526753193699/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(947641508901/2000000000000 : ℚ),(2369103772253/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(68903201739/5000000000000 : ℚ),(137806403479/10000000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(2241688477671/5000000000000 : ℚ),(4483376955343/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-41820200065123/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (101975536389881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15341477395180207/122347250000000000 : ℚ), (-84823807440967/380000000000000 : ℚ), (-60999592924423/52050781250000 : ℚ)]
          pairSlope := ![(12907373187935261/19116757812500000 : ℚ), (326690391473817/418000000000000 : ℚ), (113050374174423/52050781250000 : ℚ)]
          pairLower := ![(779/3808 : ℚ), (11/30 : ℚ), (7703/10368 : ℚ)]
          pairUpper := ![(186/281 : ℚ), (143/238 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2987157147507/10000000000000 : ℚ),(746789286877/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(927050330817/2000000000000 : ℚ),(2317625827043/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(127295023151/10000000000000 : ℚ),(7955938947/625000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(4417265472867/10000000000000 : ℚ),(1104316368217/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-42562274854199/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (145942549397991/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20079578766893089/671982500000000000 : ℚ), (0 : ℚ), (-1305493030789513/1757000000000000 : ℚ)]
            pairSlope := ![(703297802460303/2099945312500000 : ℚ), (45415221891/250000000000 : ℚ), (112837532256747/68632812500000 : ℚ)]
            pairLower := ![(53/562 : ℚ), (0 : ℚ), (50/81 : ℚ)]
            pairUpper := ![(1201/2592 : ℚ), (11/30 : ℚ), (18071/20736 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1251831613357/10000000000000 : ℚ),(625915806679/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1351319901833/5000000000000 : ℚ),(2702639803667/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17031652827/10000000000000 : ℚ),(4257913207/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(2718375583709/10000000000000 : ℚ),(271837558371/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1253001605747/10000000000000 : ℚ),(313250401437/2500000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(689754344507/1000000000000 : ℚ),(6897543445071/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-16864048319143/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (57213529048269/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19427702991381701/671982500000000000 : ℚ), (0 : ℚ), (-1986518290374949/2635500000000000 : ℚ)]
            pairSlope := ![(846841865743323/2624931640625000 : ℚ), (950249594091/5500000000000 : ℚ), (56655107326071/34316406250000 : ℚ)]
            pairLower := ![(53/562 : ℚ), (0 : ℚ), (50/81 : ℚ)]
            pairUpper := ![(1201/2592 : ℚ), (11/30 : ℚ), (18071/20736 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1204574879937/10000000000000 : ℚ),(602287439969/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2600614956739/10000000000000 : ℚ),(130030747837/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15135046987/10000000000000 : ℚ),(3783761747/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(2653589316419/10000000000000 : ℚ),(132679465821/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1205721563563/10000000000000 : ℚ),(301430390891/2500000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(1370052786633/2000000000000 : ℚ),(3425131966583/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-82359951777403/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (221152185261477/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-102789477431587797/622990000000000000 : ℚ), (0 : ℚ), (-198514509554689/155000000000000 : ℚ)]
            pairSlope := ![(13800658551766209/19468437500000000 : ℚ), (45415221891/250000000000 : ℚ), (353514509554689/155000000000000 : ℚ)]
            pairLower := ![(311/1124 : ℚ), (0 : ℚ), (131/162 : ℚ)]
            pairUpper := ![(401/648 : ℚ), (11/30 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2422351522863/10000000000000 : ℚ),(151396970179/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163816433527/400000000000 : ℚ),(127981588693/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(38930862283/1250000000000 : ℚ),(62289379653/2000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(563562333883/1000000000000 : ℚ),(5635623338831/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-33034077768689/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (87764147907293/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6356487171243437/38936875000000000 : ℚ), (0 : ℚ), (-203336711816749/155000000000000 : ℚ)]
            pairSlope := ![(13541684559935157/19468437500000000 : ℚ), (950249594091/5500000000000 : ℚ), (358336711816749/155000000000000 : ℚ)]
            pairLower := ![(311/1124 : ℚ), (0 : ℚ), (131/162 : ℚ)]
            pairUpper := ![(401/648 : ℚ), (11/30 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(589894245869/2500000000000 : ℚ),(2359576983477/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3989279450331/10000000000000 : ℚ),(997319862583/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(58413564651/2000000000000 : ℚ),(36508477907/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(557608997757/1000000000000 : ℚ),(5576089977571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-3041708567899/8000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (210314508303123/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-339444287570155559/2353070000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (-19757519072312917/21990000000000000 : ℚ)]
            pairSlope := ![(23904892431479943/36766718750000000 : ℚ), (60016664527131/126875000000000 : ℚ), (52537116324429/28632812500000 : ℚ)]
            pairLower := ![(2375/8992 : ℚ), (3/16 : ℚ), (893/1296 : ℚ)]
            pairUpper := ![(761/1296 : ℚ), (20/39 : ℚ), (9343/10368 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2236550417571/10000000000000 : ℚ),(559137604393/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(973678279181/2500000000000 : ℚ),(155788524669/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8584791941/312500000000 : ℚ),(274713342113/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(182909153227/500000000000 : ℚ),(3658183064541/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1187613357119/5000000000000 : ℚ),(2375226714239/10000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(3774910655397/5000000000000 : ℚ),(1509964262159/2000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-30455230400529/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (83339965242919/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-335007382151215471/2353070000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (-502703008067587/549750000000000 : ℚ)]
            pairSlope := ![(46792289520450063/73533437500000000 : ℚ), (3640454790219/7929687500000 : ℚ), (105838355298537/57265625000000 : ℚ)]
            pairLower := ![(2375/8992 : ℚ), (3/16 : ℚ), (893/1296 : ℚ)]
            pairUpper := ![(761/1296 : ℚ), (20/39 : ℚ), (9343/10368 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(543843400009/2500000000000 : ℚ),(2175373600037/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1894090119157/5000000000000 : ℚ),(757636047663/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257021893221/10000000000000 : ℚ),(128510946611/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(718137744563/2000000000000 : ℚ),(28052255647/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(578207952551/2500000000000 : ℚ),(462566362041/2000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(3755313903973/5000000000000 : ℚ),(7510627807947/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-23624720856433/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (277526340780291/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-705964271720425109/2144845000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (-6832257746533/5037500000000 : ℚ)]
            pairSlope := ![(68370408353991537/67026406250000000 : ℚ), (60016664527131/126875000000000 : ℚ), (11869757746533/5037500000000 : ℚ)]
            pairLower := ![(7415/17984 : ℚ), (3/16 : ℚ), (2189/2592 : ℚ)]
            pairUpper := ![(229/324 : ℚ), (20/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(868555913839/2500000000000 : ℚ),(3474223655357/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1284844170279/2500000000000 : ℚ),(5139376681117/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(228584687643/2500000000000 : ℚ),(914338750573/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(3168247261337/5000000000000 : ℚ),(253459780907/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-9539226712573/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (110874199336879/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1412240422615224141/4289690000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (-35024960447549/25187500000000 : ℚ)]
            pairSlope := ![(67738151508934383/67026406250000000 : ℚ), (3640454790219/7929687500000 : ℚ), (60212460447549/25187500000000 : ℚ)]
            pairLower := ![(7415/17984 : ℚ), (3/16 : ℚ), (2189/2592 : ℚ)]
            pairUpper := ![(229/324 : ℚ), (20/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170343334153/500000000000 : ℚ),(3406866683061/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2519868166747/5000000000000 : ℚ),(1007947266699/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(174943723063/2000000000000 : ℚ),(218679653829/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(3141590726927/5000000000000 : ℚ),(1256636290771/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/2 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/4 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 2 (1/8 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell1000Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-130294884956711/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (59040572104683/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-222664630384889/9630000000000000 : ℚ), (-173211223645812671/241870000000000000 : ℚ), (-469242404350151/420000000000000 : ℚ)]
        pairSlope := ![(22806598056047/60187500000000 : ℚ), (23851021565212407/15116875000000000 : ℚ), (9152574487911/4375000000000 : ℚ)]
        pairLower := ![(1/16 : ℚ), (186/281 : ℚ), (1997/2592 : ℚ)]
        pairUpper := ![(1093/2080 : ℚ), (515/648 : ℚ), (2459/2592 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153288099949/400000000000 : ℚ),(1916101249363/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2733359819661/5000000000000 : ℚ),(5466719639323/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(618181915223/1250000000000 : ℚ),(989091064357/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(351992515061/2000000000000 : ℚ),(879981287653/5000000000000 : ℚ)⟩, ⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(8674281965007/10000000000000 : ℚ),(542142622813/625000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-2108252185103/3200000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (118150500282551/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-216214551135107/9630000000000000 : ℚ), (-21938421276369289/30233750000000000 : ℚ), (-5992774782619/5250000000000 : ℚ)]
        pairSlope := ![(22091669957357/60187500000000 : ℚ), (4782953183549823/3023375000000000 : ℚ), (462691259019/218750000000 : ℚ)]
        pairLower := ![(1/16 : ℚ), (186/281 : ℚ), (1997/2592 : ℚ)]
        pairUpper := ![(1093/2080 : ℚ), (515/648 : ℚ), (2459/2592 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150589441793/400000000000 : ℚ),(1882368022413/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537047728557/1000000000000 : ℚ),(5370477285571/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(4881389201729/10000000000000 : ℚ),(488138920173/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1704242039989/10000000000000 : ℚ),(170424203999/1000000000000 : ℚ)⟩, ⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(8651466127069/10000000000000 : ℚ),(865146612707/1000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-165392884945387/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (343039043118483/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-936901922756591/6867500000000000 : ℚ), (-173211223645812671/241870000000000000 : ℚ), (-134219506738589/92968750000000 : ℚ)]
        pairSlope := ![(6001792986969/8584375000000 : ℚ), (23851021565212407/15116875000000000 : ℚ), (227188256738589/92968750000000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (186/281 : ℚ), (4589/5184 : ℚ)]
        pairUpper := ![(257/390 : ℚ), (515/648 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4864496616039/10000000000000 : ℚ),(121612415401/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1588143718141/2500000000000 : ℚ),(1270514974513/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(719520670693/1000000000000 : ℚ),(7195206706931/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-2688006646739/3200000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (137904004933849/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-741188595867193/5494000000000000 : ℚ), (-21938421276369289/30233750000000000 : ℚ), (-68880685087237/46484375000000 : ℚ)]
        pairSlope := ![(58948491495309/85843750000000 : ℚ), (4782953183549823/3023375000000000 : ℚ), (115365060087237/46484375000000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (186/281 : ℚ), (4589/5184 : ℚ)]
        pairUpper := ![(257/390 : ℚ), (515/648 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192000474767/400000000000 : ℚ),(600001483647/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6268363860629/10000000000000 : ℚ),(626836386063/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(1430295999569/2000000000000 : ℚ),(3575739998923/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-178705023104363/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (360173421025479/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11932188224521503/57410000000000000 : ℚ), (-440558344894490607/459230000000000000 : ℚ), (-12596456018110061/9470000000000000 : ℚ)]
            pairSlope := ![(688394824813289/897031250000000 : ℚ), (5411401317033723/2870187500000000 : ℚ), (85764752918019/36992187500000 : ℚ)]
            pairLower := ![(11/32 : ℚ), (472/605 : ℚ), (3001/3456 : ℚ)]
            pairUpper := ![(13375/22208 : ℚ), (1087/1296 : ℚ), (4975/5184 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5256030091303/10000000000000 : ℚ),(657003761413/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3334939083569/5000000000000 : ℚ),(6669878167139/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2557843029757/5000000000000 : ℚ),(1023137211903/2000000000000 : ℚ)⟩, ⟨(3415380627419/5000000000000 : ℚ),(6830761254839/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2543417898541/10000000000000 : ℚ),(1271708949271/5000000000000 : ℚ)⟩, ⟨(19437315613/31250000000 : ℚ),(6219940996161/10000000000000 : ℚ)⟩, ⟨(2237102368759/2500000000000 : ℚ),(8948409475037/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-72713136040493/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (144999858700301/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5917612690285901/28705000000000000 : ℚ), (-112187430109223249/114807500000000000 : ℚ), (-6454449745419097/4735000000000000 : ℚ)]
            pairSlope := ![(338197728256427/448515625000000 : ℚ), (10907614232510589/5740375000000000 : ℚ), (86965609157127/36992187500000 : ℚ)]
            pairLower := ![(11/32 : ℚ), (472/605 : ℚ), (3001/3456 : ℚ)]
            pairUpper := ![(13375/22208 : ℚ), (1087/1296 : ℚ), (4975/5184 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2596897715731/5000000000000 : ℚ),(5193795431463/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1318180533639/2000000000000 : ℚ),(1647725667049/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(5052580201363/10000000000000 : ℚ),(1263145050341/2500000000000 : ℚ)⟩, ⟨(6782717349463/10000000000000 : ℚ),(847839668683/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2479744526227/10000000000000 : ℚ),(619936131557/2500000000000 : ℚ)⟩, ⟨(770686062469/1250000000000 : ℚ),(6165488499753/10000000000000 : ℚ)⟩, ⟨(8930016340997/10000000000000 : ℚ),(4465008170499/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-205840655139913/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (393701791871133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6644669586876237/18190000000000000 : ℚ), (-440558344894490607/459230000000000000 : ℚ), (-1060430206841/683593750000 : ℚ)]
            pairSlope := ![(303125114044049/284218750000000 : ℚ), (5411401317033723/2870187500000000 : ℚ), (1744023956841/683593750000 : ℚ)]
            pairLower := ![(29/64 : ℚ), (472/605 : ℚ), (6457/6912 : ℚ)]
            pairUpper := ![(485/694 : ℚ), (1087/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3027068457939/5000000000000 : ℚ),(6054136915879/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7290773923539/10000000000000 : ℚ),(364538696177/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2557843029757/5000000000000 : ℚ),(1023137211903/2000000000000 : ℚ)⟩, ⟨(8320569523041/10000000000000 : ℚ),(4160284761521/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(19437315613/31250000000 : ℚ),(6219940996161/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-83973876959529/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (158913298694293/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19965461553103757/54570000000000000 : ℚ), (-112187430109223249/114807500000000000 : ℚ), (-28334771355133/17773437500000 : ℚ)]
            pairSlope := ![(901845081209119/852656250000000 : ℚ), (10907614232510589/5740375000000000 : ℚ), (46108208855133/17773437500000 : ℚ)]
            pairLower := ![(29/64 : ℚ), (472/605 : ℚ), (6457/6912 : ℚ)]
            pairUpper := ![(485/694 : ℚ), (1087/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(749766758567/1250000000000 : ℚ),(5998134068537/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7223331758831/10000000000000 : ℚ),(451458234927/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(5052580201363/10000000000000 : ℚ),(1263145050341/2500000000000 : ℚ)⟩, ⟨(207307214023/250000000000 : ℚ),(8292288560921/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(770686062469/1250000000000 : ℚ),(6165488499753/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-211589903450613/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (400590037978857/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-465704412324619/1142500000000000 : ℚ), (-422727548191519/380000000000000 : ℚ), (-2167058537972939/1537000000000000 : ℚ)]
            pairSlope := ![(20228495162129/17851562500000 : ℚ), (1022159820518397/494000000000000 : ℚ), (144284918823963/60039062500000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (91/110 : ℚ), (6197/6912 : ℚ)]
            pairUpper := ![(1973/2776 : ℚ), (143/162 : ℚ), (629/648 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1555808113607/2500000000000 : ℚ),(6223232454429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1483666807329/2000000000000 : ℚ),(3709167018323/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(3723316666659/5000000000000 : ℚ),(7446633333319/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3977503618067/10000000000000 : ℚ),(994375904517/2500000000000 : ℚ)⟩, ⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(9227928627441/10000000000000 : ℚ),(4613964313721/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-86363362099501/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (161776169401297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4112065411146923/10054000000000000 : ℚ), (-431767107094131/380000000000000 : ℚ), (-2223160385929197/1537000000000000 : ℚ)]
            pairSlope := ![(884136969606349/785468750000000 : ℚ), (206597571985827/98800000000000 : ℚ), (146457728455347/60039062500000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (91/110 : ℚ), (6197/6912 : ℚ)]
            pairUpper := ![(1973/2776 : ℚ), (143/162 : ℚ), (629/648 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3084405789267/5000000000000 : ℚ),(1233762315707/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7353462245513/10000000000000 : ℚ),(3676731122757/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(740608783433/1000000000000 : ℚ),(7406087834331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1955086463909/5000000000000 : ℚ),(3910172927819/10000000000000 : ℚ)⟩, ⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(9214207938717/10000000000000 : ℚ),(4607103969359/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-46846899197823/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (427072902644709/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-53798581207860649/93570000000000000 : ℚ), (-422727548191519/380000000000000 : ℚ), (-22102674798991/13964843750000 : ℚ)]
            pairSlope := ![(1018363289559769/731015625000000 : ℚ), (1022159820518397/494000000000000 : ℚ), (36067518548991/13964843750000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (91/110 : ℚ), (13109/13824 : ℚ)]
            pairUpper := ![(271/347 : ℚ), (143/162 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6889249882031/10000000000000 : ℚ),(430578117627/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7908757456383/10000000000000 : ℚ),(15446791907/19531250000 : ℚ)⟩]
            lowerPowers := ![⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(4332082989833/5000000000000 : ℚ),(8664165979667/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩, ⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-95786246925667/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (172796173815419/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-54310743470850967/93570000000000000 : ℚ), (-431767107094131/380000000000000 : ℚ), (-1747925053903/1074218750000 : ℚ)]
            pairSlope := ![(254396976508621/182753906250000 : ℚ), (206597571985827/98800000000000 : ℚ), (2822143803903/1074218750000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (91/110 : ℚ), (13109/13824 : ℚ)]
            pairUpper := ![(271/347 : ℚ), (143/162 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6841874780403/10000000000000 : ℚ),(1710468695101/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(981796442133/1250000000000 : ℚ),(1570874307413/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(4320595010171/5000000000000 : ℚ),(8641190020343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩, ⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (5/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-169226180612629/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (69604741089279/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-897183420720730553/3699830000000000000 : ℚ), (-1389993429004007/1520000000000000 : ℚ), (-56514709348319839/45190000000000000 : ℚ)]
            pairSlope := ![(2425343591255429/2890492187500000 : ℚ), (3615770081876051/1976000000000000 : ℚ), (49260775728159/22065429687500 : ℚ)]
            pairLower := ![(2059/5552 : ℚ), (429/562 : ℚ), (4351/5184 : ℚ)]
            pairUpper := ![(2609/4160 : ℚ), (91/110 : ℚ), (13109/13824 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1244310151563/2500000000000 : ℚ),(4977240606253/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(402805214637/625000000000 : ℚ),(6444883434193/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(85855597261/1250000000000 : ℚ),(686844778089/10000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(623153507951/1000000000000 : ℚ),(6231535079511/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(709362179061/2500000000000 : ℚ),(567489743249/2000000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(4332082989833/5000000000000 : ℚ),(8664165979667/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-68786838555397/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (139967248781239/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-892247058724188779/3699830000000000000 : ℚ), (-707296166698591/760000000000000 : ℚ), (-578520294573649/451900000000000 : ℚ)]
            pairSlope := ![(9556165888955283/11561968750000000 : ℚ), (1820458788088787/988000000000000 : ℚ), (199583668723851/88261718750000 : ℚ)]
            pairLower := ![(2059/5552 : ℚ), (429/562 : ℚ), (4351/5184 : ℚ)]
            pairUpper := ![(2609/4160 : ℚ), (91/110 : ℚ), (13109/13824 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2456672805549/5000000000000 : ℚ),(4913345611099/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3181073835937/5000000000000 : ℚ),(407177451/640000000 : ℚ)⟩]
            lowerPowers := ![⟨(326805193463/5000000000000 : ℚ),(653610386927/10000000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(6177194110171/10000000000000 : ℚ),(1544298527543/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2772024461179/10000000000000 : ℚ),(138601223059/500000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(4320595010171/5000000000000 : ℚ),(8641190020343/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-202346368559637/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (389480419135467/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-280942910853082421/644888750000000000 : ℚ), (-1389993429004007/1520000000000000 : ℚ), (-14122789284959/9296875000000 : ℚ)]
            pairSlope := ![(38163464727195171/32244437500000000 : ℚ), (3615770081876051/1976000000000000 : ℚ), (23419664284959/9296875000000 : ℚ)]
            pairLower := ![(5483/11104 : ℚ), (429/562 : ℚ), (9535/10368 : ℚ)]
            pairUpper := ![(571/780 : ℚ), (91/110 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1487840945291/2500000000000 : ℚ),(1190272756233/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180315008859/250000000000 : ℚ),(7212600354361/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(92989680991/625000000000 : ℚ),(1487834895857/10000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(3988039197563/5000000000000 : ℚ),(7976078395127/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-3300887750791/3200000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (157159551635911/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2258028749726295687/5159110000000000000 : ℚ), (-707296166698591/760000000000000 : ℚ), (-50779706111623/32539062500000 : ℚ)]
            pairSlope := ![(37959366239689869/32244437500000000 : ℚ), (1820458788088787/988000000000000 : ℚ), (83318768611623/32539062500000 : ℚ)]
            pairLower := ![(5483/11104 : ℚ), (429/562 : ℚ), (9535/10368 : ℚ)]
            pairUpper := ![(571/780 : ℚ), (91/110 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47155539297/80000000000 : ℚ),(2947221206063/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142872319669/200000000000 : ℚ),(7143615983451/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1436255418437/10000000000000 : ℚ),(718127709219/5000000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(7942746454033/10000000000000 : ℚ),(3971373227017/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-203538312885949/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (390923393458239/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-28765820695906419/64430800000000000 : ℚ), (-12966726356443699/12065000000000000 : ℚ), (-12372978153019413/9190000000000000 : ℚ)]
            pairSlope := ![(2409409590772873/2013462500000000 : ℚ), (76352693643413/37703125000000 : ℚ), (83854234278063/35898437500000 : ℚ)]
            pairLower := ![(5615/11104 : ℚ), (915/1124 : ℚ), (9059/10368 : ℚ)]
            pairUpper := ![(379/520 : ℚ), (529/605 : ℚ), (1663/1728 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93537827613/156250000000 : ℚ),(5986420967233/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3619661050539/5000000000000 : ℚ),(7239322101079/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1586535631449/10000000000000 : ℚ),(31730712629/200000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(3473043607889/5000000000000 : ℚ),(6946087215779/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1064282320291/2500000000000 : ℚ),(851425856233/2000000000000 : ℚ)⟩, ⟨(278388181609/400000000000 : ℚ),(3479852270113/5000000000000 : ℚ)⟩, ⟨(281767566757/312500000000 : ℚ),(360662485449/400000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-83017329072101/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (157758965130063/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-722741484149100697/1610770000000000000 : ℚ), (-45001108756208379/41021000000000000 : ℚ), (-1585334315533629/1148750000000000 : ℚ)]
            pairSlope := ![(2996405460356633/2516828125000000 : ℚ), (41949448122536339/20510500000000000 : ℚ), (42523427266983/17949218750000 : ℚ)]
            pairLower := ![(5615/11104 : ℚ), (915/1124 : ℚ), (9059/10368 : ℚ)]
            pairUpper := ![(379/520 : ℚ), (529/605 : ℚ), (1663/1728 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2964904609717/5000000000000 : ℚ),(1185961843887/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3585431025683/5000000000000 : ℚ),(7170862051367/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(766678615519/5000000000000 : ℚ),(1533357231039/10000000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(6899370947763/10000000000000 : ℚ),(1724842736941/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(83806678389/200000000000 : ℚ),(4190333919451/10000000000000 : ℚ)⟩, ⟨(6913147414773/10000000000000 : ℚ),(3456573707387/5000000000000 : ℚ)⟩, ⟨(1799858656387/2000000000000 : ℚ),(562455830121/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-231349461605679/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (423753328533933/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-353661117944540903/549081875000000000 : ℚ), (-12966726356443699/12065000000000000 : ℚ), (-289554508267/185937500000 : ℚ)]
            pairSlope := ![(819106729527333/549081875000000 : ℚ), (76352693643413/37703125000000 : ℚ), (475492008267/185937500000 : ℚ)]
            pairLower := ![(13375/22208 : ℚ), (915/1124 : ℚ), (19427/20736 : ℚ)]
            pairUpper := ![(157/195 : ℚ), (529/605 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6804395929577/10000000000000 : ℚ),(3402197964789/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7847283861739/10000000000000 : ℚ),(392364193087/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2543417898541/10000000000000 : ℚ),(1271708949271/5000000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(4192837640287/5000000000000 : ℚ),(335427011223/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩, ⟨(278388181609/400000000000 : ℚ),(3479852270113/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-94584750472951/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (34282741963459/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5724000307363329557/8785310000000000000 : ℚ), (-45001108756208379/41021000000000000 : ℚ), (-40919229301693/25566406250000 : ℚ)]
            pairSlope := ![(8200908748471101/5490818750000000 : ℚ), (41949448122536339/20510500000000000 : ℚ), (66485635551693/25566406250000 : ℚ)]
            pairLower := ![(13375/22208 : ℚ), (915/1124 : ℚ), (19427/20736 : ℚ)]
            pairUpper := ![(157/195 : ℚ), (529/605 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6756053605209/10000000000000 : ℚ),(675605360521/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3895766132211/5000000000000 : ℚ),(7791532264423/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2479744526227/10000000000000 : ℚ),(619936131557/2500000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(8358379369093/10000000000000 : ℚ),(4179189684547/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩, ⟨(6913147414773/10000000000000 : ℚ),(3456573707387/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1001Data) reserveBounds (by decide +kernel)

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 2 cell1000Proof cell1001Proof

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (1/8 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 2 (1/8 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-21980043956297/40000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (53039911473063/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-5654712866633393/93410000000000000 : ℚ), (-2981076943373/5000000000000 : ℚ), (-5545808783737399/6017500000000000 : ℚ)]
        pairSlope := ![(359345687771421/729765625000000 : ℚ), (10102399709871/7150000000000 : ℚ), (351537925788531/188046875000000 : ℚ)]
        pairLower := ![(41/312 : ℚ), (143/238 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(311/544 : ℚ), (429/562 : ℚ), (9535/10368 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404044925667/1250000000000 : ℚ),(3232359405337/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1227775728543/2500000000000 : ℚ),(4911102914173/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(834312989/200000000000 : ℚ),(41715649451/10000000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1104856882859/5000000000000 : ℚ),(2209713765719/10000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(3988039197563/5000000000000 : ℚ),(7976078395127/10000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-44316424118411/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (105808058703237/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-5533681622078701/93410000000000000 : ℚ), (-228818572568471/380000000000000 : ℚ), (-22589134267236317/24070000000000000 : ℚ)]
        pairSlope := ![(1399659448929027/2919062500000000 : ℚ), (38370252495971081/27170000000000000 : ℚ), (354304491195573/188046875000000 : ℚ)]
        pairLower := ![(41/312 : ℚ), (143/238 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(311/544 : ℚ), (429/562 : ℚ), (9535/10368 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3165458865599/10000000000000 : ℚ),(1978411791/6250000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4809457213783/10000000000000 : ℚ),(601182151723/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3769037621/1000000000000 : ℚ),(37690376211/10000000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2148790600839/10000000000000 : ℚ),(53719765021/250000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(7942746454033/10000000000000 : ℚ),(3971373227017/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-157198195958201/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (332237070790731/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-876422085093503/3522500000000000 : ℚ), (-2981076943373/5000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
        pairSlope := ![(5053515687441/5503906250000 : ℚ), (10102399709871/7150000000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
        pairLower := ![(67/208 : ℚ), (143/238 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(49/68 : ℚ), (429/562 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462347635171/1000000000000 : ℚ),(4623476351711/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(769067293497/1250000000000 : ℚ),(6152538347977/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(469494990691/10000000000000 : ℚ),(117373747673/2500000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-63810535885499/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (133435911203969/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-436894209212437/1761250000000000 : ℚ), (-228818572568471/380000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
        pairSlope := ![(799450258942023/880625000000000 : ℚ), (38370252495971081/27170000000000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
        pairLower := ![(67/208 : ℚ), (143/238 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(49/68 : ℚ), (429/562 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4557895420391/10000000000000 : ℚ),(569736927549/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6065268691089/10000000000000 : ℚ),(606526869109/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3465944201/78125000000 : ℚ),(443640857729/10000000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-160070283796851/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (336046182296571/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3751378657447314897/13786990000000000000 : ℚ), (-354433781315846521/410210000000000000 : ℚ), (-1027081281112969/875000000000000 : ℚ)]
            pairSlope := ![(3867435769412631/4308434375000000 : ℚ), (181134833748651417/102552500000000000 : ℚ), (14683384703889/6835937500000 : ℚ)]
            pairLower := ![(1223/3120 : ℚ), (386/519 : ℚ), (8401/10368 : ℚ)]
            pairUpper := ![(17933/27712 : ℚ), (915/1124 : ℚ), (19427/20736 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(941589904687/2000000000000 : ℚ),(1176987380859/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(388942340621/625000000000 : ℚ),(6223077449937/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(199422446029/2500000000000 : ℚ),(797689784117/10000000000000 : ℚ)⟩, ⟨(89921564029/200000000000 : ℚ),(4496078201451/10000000000000 : ℚ)⟩, ⟨(5666529965039/10000000000000 : ℚ),(70831624563/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(1543937498623/5000000000000 : ℚ),(3087874997247/10000000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(4192837640287/5000000000000 : ℚ),(335427011223/400000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-64998175049651/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (135011019421949/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-467273665148885507/1723373750000000000 : ℚ), (-72066190494205557/82042000000000000 : ℚ), (-5250946283956127/4375000000000000 : ℚ)]
            pairSlope := ![(3816811856608257/4308434375000000 : ℚ), (11387883005465643/6409531250000000 : ℚ), (2321275537566/1068115234375 : ℚ)]
            pairLower := ![(1223/3120 : ℚ), (386/519 : ℚ), (8401/10368 : ℚ)]
            pairUpper := ![(17933/27712 : ℚ), (915/1124 : ℚ), (19427/20736 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4642726789259/10000000000000 : ℚ),(232136339463/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6136864519179/10000000000000 : ℚ),(306843225959/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152239594659/2000000000000 : ℚ),(47574873331/625000000000 : ℚ)⟩, ⟨(2215005750721/5000000000000 : ℚ),(4430011501443/10000000000000 : ℚ)⟩, ⟨(5607237991237/10000000000000 : ℚ),(2803618995619/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(604281029681/2000000000000 : ℚ),(1510702574203/5000000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(8358379369093/10000000000000 : ℚ),(4179189684547/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-195682401796813/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (381354187213269/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1429479863218532889/2986765000000000000 : ℚ), (-199013257583018983/192850000000000000 : ℚ), (-73262517280807/57040000000000 : ℚ)]
            pairSlope := ![(46587644549533191/37334562500000000 : ℚ), (190388941721583243/96425000000000000 : ℚ), (6320698587009/2785156250000 : ℚ)]
            pairLower := ![(3259/6240 : ℚ), (829/1038 : ℚ), (17645/20736 : ℚ)]
            pairUpper := ![(2575/3464 : ℚ), (243/281 : ℚ), (2473/2592 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(719420594841/1250000000000 : ℚ),(5755364758729/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7062114578023/10000000000000 : ℚ),(882764322253/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2704888747/15625000000 : ℚ),(1731128798081/10000000000000 : ℚ)⟩, ⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(3233635293487/5000000000000 : ℚ),(258690823479/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(4489916300273/10000000000000 : ℚ),(2244958150137/5000000000000 : ℚ)⟩, ⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩, ⟨(2202067515911/2500000000000 : ℚ),(1761654012729/2000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-79754976895983/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (153785130291551/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1438405046419573087/2986765000000000000 : ℚ), (-202988907084345843/192850000000000000 : ℚ), (-1875810482043043/1426000000000000 : ℚ)]
            pairSlope := ![(11601450755657919/9333640625000000 : ℚ), (48035604132161097/24106250000000000 : ℚ), (32026214906091/13925781250000 : ℚ)]
            pairLower := ![(3259/6240 : ℚ), (829/1038 : ℚ), (17645/20736 : ℚ)]
            pairUpper := ![(2575/3464 : ℚ), (243/281 : ℚ), (2473/2592 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5696784063997/10000000000000 : ℚ),(2848392031999/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(699023319507/1000000000000 : ℚ),(6990233195071/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1675808425693/10000000000000 : ℚ),(837904212847/5000000000000 : ℚ)⟩, ⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(3207641843787/5000000000000 : ℚ),(256611347503/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(4423827791041/10000000000000 : ℚ),(2211913895521/5000000000000 : ℚ)⟩, ⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩, ⟨(219689897571/250000000000 : ℚ),(8787595902841/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-151232708836209/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (324241919179767/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-499564981309929519/1678882000000000000 : ℚ), (-11116346990584103/13775000000000000 : ℚ), (-65774506646710237/59810000000000000 : ℚ)]
            pairSlope := ![(124123945098268199/131162656250000000 : ℚ), (5829567862966989/3443750000000000 : ℚ), (241216051859037/116816406250000 : ℚ)]
            pairLower := ![(2833/6928 : ℚ), (49/68 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(5053/7616 : ℚ), (829/1038 : ℚ), (38381/41472 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2224010424061/5000000000000 : ℚ),(4448020848123/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(600447998481/1000000000000 : ℚ),(6004479984811/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5588618901/62500000000 : ℚ),(894179024161/10000000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3303089791297/10000000000000 : ℚ),(1651544895649/5000000000000 : ℚ)⟩, ⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(8112888855899/10000000000000 : ℚ),(81128888559/100000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-61345035264251/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (130131565054447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-62323297417091627/209860250000000000 : ℚ), (-22574354071640827/27550000000000000 : ℚ), (-33588063600242477/29905000000000000 : ℚ)]
            pairSlope := ![(61341422472629383/65581328125000000 : ℚ), (11713548928807671/6887500000000000 : ℚ), (121889117378007/58408203125000 : ℚ)]
            pairLower := ![(2833/6928 : ℚ), (49/68 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(5053/7616 : ℚ), (829/1038 : ℚ), (38381/41472 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4381788233159/10000000000000 : ℚ),(109544705829/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2957535569419/5000000000000 : ℚ),(5915071138839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(855079338623/10000000000000 : ℚ),(6680307333/78125000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3236022241281/10000000000000 : ℚ),(1618011120641/5000000000000 : ℚ)⟩, ⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(8081530040459/10000000000000 : ℚ),(404076502023/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-188020183449611/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (371882846341071/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7153691762421531/14148789062500000 : ℚ), (-177530451471255041/180595000000000000 : ℚ), (-373342478774089/305000000000000 : ℚ)]
            pairSlope := ![(146012341790665399/113190312500000000 : ℚ), (86491103276772621/45148750000000000 : ℚ), (5251329377361/2382812500000 : ℚ)]
            pairLower := ![(7421/13856 : ℚ), (743/952 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(719/952 : ℚ), (443/519 : ℚ), (4903/5184 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221200215823/400000000000 : ℚ),(691250674447/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3443359688343/5000000000000 : ℚ),(6886719376687/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(926395225301/5000000000000 : ℚ),(1852790450603/10000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4686495921339/10000000000000 : ℚ),(234324796067/500000000000 : ℚ)⟩, ⟨(1304272057941/2000000000000 : ℚ),(3260680144853/5000000000000 : ℚ)⟩, ⟨(8603033836753/10000000000000 : ℚ),(4301516918377/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-76575395605671/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (149854823243939/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-115286603821540903/226380625000000000 : ℚ), (-361831772619517141/361190000000000000 : ℚ), (-7640625303616017/6100000000000000 : ℚ)]
            pairSlope := ![(29116258597378463/22638062500000000 : ℚ), (43605328984957593/22574375000000000 : ℚ), (212682792706119/95312500000000 : ℚ)]
            pairLower := ![(7421/13856 : ℚ), (743/952 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(719/952 : ℚ), (443/519 : ℚ), (4903/5184 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5469671114689/10000000000000 : ℚ),(546967111469/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1702895718681/2500000000000 : ℚ),(272463314989/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(897919774311/5000000000000 : ℚ),(1795839548623/10000000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4621179525467/10000000000000 : ℚ),(1155294881367/2500000000000 : ℚ)⟩, ⟨(1617484105551/2500000000000 : ℚ),(1293987284441/2000000000000 : ℚ)⟩, ⟨(8579094981687/10000000000000 : ℚ),(1072386872711/1250000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/8 : ℚ)
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-213365246145421/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (402703039490013/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-751847762632856271/1346455000000000000 : ℚ), (-165663563813592983/176510000000000000 : ℚ), (-16323815851969/10976562500000 : ℚ)]
          pairSlope := ![(5880441192296827/4207671875000000 : ℚ), (82362288236077059/44127500000000000 : ℚ), (27300378351969/10976562500000 : ℚ)]
          pairLower := ![(1093/2080 : ℚ), (386/519 : ℚ), (18769/20736 : ℚ)]
          pairUpper := ![(357/433 : ℚ), (243/281 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156886210401/250000000000 : ℚ),(6275448416041/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7457463694259/10000000000000 : ℚ),(372873184713/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(351992515061/2000000000000 : ℚ),(879981287653/5000000000000 : ℚ)⟩, ⟨(89921564029/200000000000 : ℚ),(4496078201451/10000000000000 : ℚ)⟩, ⟨(955088505457/1250000000000 : ℚ),(7640708043657/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5938638142757/10000000000000 : ℚ),(2969319071379/5000000000000 : ℚ)⟩, ⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-87101469184923/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (162654659694593/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1518079506287638381/2692910000000000000 : ℚ), (-33738440171369799/35302000000000000 : ℚ), (-8381653692401/5488281250000 : ℚ)]
          pairSlope := ![(23514377990138711/16830687500000000 : ℚ), (165976693365177801/88255000000000000 : ℚ), (13869934942401/5488281250000 : ℚ)]
          pairLower := ![(1093/2080 : ℚ), (386/519 : ℚ), (18769/20736 : ℚ)]
          pairUpper := ![(357/433 : ℚ), (243/281 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6221533513207/10000000000000 : ℚ),(777691689151/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7393393622481/10000000000000 : ℚ),(3696696811241/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1704242039989/10000000000000 : ℚ),(170424203999/1000000000000 : ℚ)⟩, ⟨(2215005750721/5000000000000 : ℚ),(4430011501443/10000000000000 : ℚ)⟩, ⟨(1520545458781/2000000000000 : ℚ),(3801363646953/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(735200666931/1250000000000 : ℚ),(5881605335449/10000000000000 : ℚ)⟩, ⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-195470383133249/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (381093977698767/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2078776986448734827/3785490000000000000 : ℚ), (-11116346990584103/13775000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(160854416565746939/118296562500000000 : ℚ), (5829567862966989/3443750000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(7633/13856 : ℚ), (49/68 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(743/952 : ℚ), (829/1038 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2874564457841/5000000000000 : ℚ),(5749128915683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(705729588331/1000000000000 : ℚ),(7057295883311/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1999194032687/10000000000000 : ℚ),(124949627043/625000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-15933392865829/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (153677112879873/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-699016728194591047/1261830000000000000 : ℚ), (-22574354071640827/27550000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(53543348894947933/39432187500000000 : ℚ), (11713548928807671/6887500000000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(7633/13856 : ℚ), (49/68 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(743/952 : ℚ), (829/1038 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71131218151/125000000000 : ℚ),(5690497452081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6985323312721/10000000000000 : ℚ),(3492661656361/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1940473946841/10000000000000 : ℚ),(970236973421/5000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-225646749301053/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (417146215389831/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-478494771217970347/637173000000000000 : ℚ), (-177530451471255041/180595000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(163041010350618701/99558281250000000 : ℚ), (86491103276772621/45148750000000000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(17933/27712 : ℚ), (743/952 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(100/119 : ℚ), (443/519 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51848977321/78125000000 : ℚ),(6636669097089/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3862464957313/5000000000000 : ℚ),(7724929914627/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1543937498623/5000000000000 : ℚ),(3087874997247/10000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩, ⟨(1304272057941/2000000000000 : ℚ),(3260680144853/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-92210628224663/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (168663073297411/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-539289702645511903/707970000000000000 : ℚ), (-361831772619517141/361190000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(3637248884534797/2212406250000000 : ℚ), (43605328984957593/22574375000000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(17933/27712 : ℚ), (743/952 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(100/119 : ℚ), (443/519 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6586473444617/10000000000000 : ℚ),(3293236722309/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76665033317/100000000000 : ℚ),(7666503331701/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(604281029681/2000000000000 : ℚ),(1510702574203/5000000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩, ⟨(1617484105551/2500000000000 : ℚ),(1293987284441/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 2 (1/8 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (1/8 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-91641721443111/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (236532959647407/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-35153901325621121/381952500000000000 : ℚ), (-1232660904895069/2755000000000000 : ℚ), (-1105918165710271/1483000000000000 : ℚ)]
        pairSlope := ![(27526378504683863/47744062500000000 : ℚ), (164446614989007/137750000000000 : ℚ), (48040293335661/28964843750000 : ℚ)]
        pairLower := ![(167/952 : ℚ), (20/39 : ℚ), (1567/2592 : ℚ)]
        pairUpper := ![(5429/8992 : ℚ), (49/68 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107813789933/400000000000 : ℚ),(1347672374163/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(438023999347/1000000000000 : ℚ),(4380239993471/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(90994409591/10000000000000 : ℚ),(11374301199/1250000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(2569637124333/10000000000000 : ℚ),(1284818562167/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1280270007721/5000000000000 : ℚ),(2560540015443/10000000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-36829699721861/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (94053813204219/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-27651495056076373/305562000000000000 : ℚ), (-123874853354011/275500000000000 : ℚ), (-11221617035539339/14830000000000000 : ℚ)]
        pairSlope := ![(26899870745707379/47744062500000000 : ℚ), (204483229079337/172187500000000 : ℚ), (193036563264591/115859375000000 : ℚ)]
        pairLower := ![(167/952 : ℚ), (20/39 : ℚ), (1567/2592 : ℚ)]
        pairUpper := ![(5429/8992 : ℚ), (49/68 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1315346418637/5000000000000 : ℚ),(105227713491/400000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534396665933/1250000000000 : ℚ),(855034665493/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(41705054391/5000000000000 : ℚ),(83410108783/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(1252891613861/5000000000000 : ℚ),(2505783227723/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(499349638833/2000000000000 : ℚ),(1248374097083/5000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-62744238499423/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (37267939493397/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-79642949255791887/829090000000000000 : ℚ), (-734365735045809/3290000000000000 : ℚ), (-2773241273753479/4950000000000000 : ℚ)]
          pairSlope := ![(13849627326184863/25909062500000000 : ℚ), (16120298696619/20562500000000 : ℚ), (39236344757253/27929687500000 : ℚ)]
          pairLower := ![(463/2248 : ℚ), (3/8 : ℚ), (169/324 : ℚ)]
          pairUpper := ![(473/864 : ℚ), (457/780 : ℚ), (17251/20736 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1845418779393/10000000000000 : ℚ),(922709389697/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3450735138277/10000000000000 : ℚ),(1725367569139/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(701760067/50000000000 : ℚ),(140352013401/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(862566484203/5000000000000 : ℚ),(1725132968407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1965793864749/10000000000000 : ℚ),(7863175459/40000000000 : ℚ)⟩, ⟨(1180560687711/5000000000000 : ℚ),(2361121375423/10000000000000 : ℚ)⟩, ⟨(6084726830323/10000000000000 : ℚ),(1521181707581/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-25039873870043/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (73577236579231/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2441970842581909/25909062500000000 : ℚ), (-36444611802121/164500000000000 : ℚ), (-560035576814071/990000000000000 : ℚ)]
          pairSlope := ![(674396734920219/1295453125000000 : ℚ), (990208855701/1285156250000 : ℚ), (1961598056823/1396484375000 : ℚ)]
          pairLower := ![(463/2248 : ℚ), (3/8 : ℚ), (169/324 : ℚ)]
          pairUpper := ![(473/864 : ℚ), (457/780 : ℚ), (17251/20736 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1788562419287/10000000000000 : ℚ),(223570302411/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334441984451/1000000000000 : ℚ),(3344419844511/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(129690415407/10000000000000 : ℚ),(8105650963/625000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(834948452177/5000000000000 : ℚ),(333979380871/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1907459586147/10000000000000 : ℚ),(476864896537/2500000000000 : ℚ)⟩, ⟨(459768685487/2000000000000 : ℚ),(574710856859/2500000000000 : ℚ)⟩, ⟨(3014501848647/5000000000000 : ℚ),(1205800739459/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-89600521723701/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (46640391129819/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-150792481188239207/733810000000000000 : ℚ), (-208480744903387/593500000000000 : ℚ), (-3864187965023267/5562000000000000 : ℚ)]
          pairSlope := ![(8945443829032713/11465781250000000 : ℚ), (4753503531387/4636718750000 : ℚ), (6367591061481/4023437500000 : ℚ)]
          pairLower := ![(2923/8992 : ℚ), (15/32 : ℚ), (769/1296 : ℚ)]
          pairUpper := ![(271/432 : ℚ), (257/390 : ℚ), (8933/10368 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131765473123/500000000000 : ℚ),(2635309462461/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2159277367121/5000000000000 : ℚ),(4318554734243/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48120019677/1000000000000 : ℚ),(481200196771/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(610812086333/2500000000000 : ℚ),(2443248345333/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(354912243821/1250000000000 : ℚ),(2839297950569/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(3344154526493/5000000000000 : ℚ),(6688309052987/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-35994348462489/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (92690616084627/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-149632628604844977/733810000000000000 : ℚ), (-4171482268921141/11870000000000000 : ℚ), (-19577815528555031/27810000000000000 : ℚ)]
          pairSlope := ![(17593916406849567/22931562500000000 : ℚ), (1506405932967/1483750000000 : ℚ), (3193773577311/2011718750000 : ℚ)]
          pairLower := ![(2923/8992 : ℚ), (15/32 : ℚ), (769/1296 : ℚ)]
          pairUpper := ![(271/432 : ℚ), (257/390 : ℚ), (8933/10368 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40172263909/156250000000 : ℚ),(2571024890177/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1053302455507/2500000000000 : ℚ),(4213209822029/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(454908887963/10000000000000 : ℚ),(113727221991/2500000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(595077717991/2500000000000 : ℚ),(476062174393/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(173366532719/625000000000 : ℚ),(554772904701/2000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(414917227607/625000000000 : ℚ),(6638675641713/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-138563013778691/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (306862794889767/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17743269502281029/54190000000000000 : ℚ), (-1957442442234527/2819125000000000 : ℚ), (-1207684141443417/1236875000000000 : ℚ)]
          pairSlope := ![(4258427181073937/4233593750000000 : ℚ), (8715606383956017/5638250000000000 : ℚ), (297860695362783/154609375000000 : ℚ)]
          pairLower := ![(115/272 : ℚ), (257/390 : ℚ), (3749/5184 : ℚ)]
          pairUpper := ![(12385/17984 : ℚ), (743/952 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(815076551639/2000000000000 : ℚ),(1018845689549/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(568264434981/1000000000000 : ℚ),(5682644349811/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(244617845489/2500000000000 : ℚ),(978471381957/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(4168465470897/10000000000000 : ℚ),(2084232735449/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3652802875199/10000000000000 : ℚ),(2283001797/6250000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-56114789199193/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (122957225150551/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-665260691520913/2032125000000000 : ℚ), (-158576147837410183/225530000000000000 : ℚ), (-19694226409769191/19790000000000000 : ℚ)]
          pairSlope := ![(316244800084139/317519531250000 : ℚ), (4366743940141401/2819125000000000 : ℚ), (60087827548341/30921875000000 : ℚ)]
          pairLower := ![(115/272 : ℚ), (257/390 : ℚ), (3749/5184 : ℚ)]
          pairUpper := ![(12385/17984 : ℚ), (743/952 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125256225891/312500000000 : ℚ),(4008199228513/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(558896477957/1000000000000 : ℚ),(5588964779571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(937248113359/10000000000000 : ℚ),(11715601417/125000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(102536559117/250000000000 : ℚ),(4101462364681/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3585310077639/10000000000000 : ℚ),(89632751941/250000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-176885662209357/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (357860287212849/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1304310172972319747/2430030000000000000 : ℚ), (-8880783589944269/10051000000000000 : ℚ), (-18028041858561147/16070000000000000 : ℚ)]
          pairSlope := ![(2035427254458703/1518768750000000 : ℚ), (4511507194538253/2512750000000000 : ℚ), (65683715493663/31386718750000 : ℚ)]
          pairLower := ![(2081/3808 : ℚ), (571/780 : ℚ), (8113/10368 : ℚ)]
          pairUpper := ![(1739/2248 : ℚ), (100/119 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650314934593/1250000000000 : ℚ),(1040503895349/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6627042355793/10000000000000 : ℚ),(3313521177897/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19563784907/100000000000 : ℚ),(1956378490701/10000000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(2578597281403/5000000000000 : ℚ),(5157194562807/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(99997429991/200000000000 : ℚ),(4999871499551/10000000000000 : ℚ)⟩, ⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-14391844055839/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (144041330933907/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1315214909607051899/2430030000000000000 : ℚ), (-90328464124176049/100510000000000000 : ℚ), (-18419418230733091/16070000000000000 : ℚ)]
          pairSlope := ![(50792934972869803/37969218750000000 : ℚ), (908111266405707/502550000000000 : ℚ), (265633883864919/125546875000000 : ℚ)]
          pairLower := ![(2081/3808 : ℚ), (571/780 : ℚ), (8113/10368 : ℚ)]
          pairUpper := ![(1739/2248 : ℚ), (100/119 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1027988861131/2000000000000 : ℚ),(642493038207/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1636833306067/2500000000000 : ℚ),(6547333224269/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(474538709691/2500000000000 : ℚ),(379630967753/2000000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(5094338988427/10000000000000 : ℚ),(1273584747107/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2468050324459/5000000000000 : ℚ),(4936100648919/10000000000000 : ℚ)⟩, ⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-122740535495301/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (284307539119533/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-231224064037619671/638530000000000000 : ℚ), (-341176906365259/661250000000000 : ℚ), (-9903961595034209/11722500000000000 : ℚ)]
          pairSlope := ![(10644903474623181/9977031250000000 : ℚ), (42758921525229/33062500000000 : ℚ), (18013171013253/10175781250000 : ℚ)]
          pairLower := ![(1997/4496 : ℚ), (9/16 : ℚ), (431/648 : ℚ)]
          pairUpper := ![(611/864 : ℚ), (571/780 : ℚ), (18481/20736 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180500787493/500000000000 : ℚ),(3610015749861/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5264954428139/10000000000000 : ℚ),(263247721407/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4366664173/39062500000 : ℚ),(1117866028289/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(3325340437627/10000000000000 : ℚ),(831335109407/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1961978153807/5000000000000 : ℚ),(784791261523/2000000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(7328267329461/10000000000000 : ℚ),(3664133664731/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-49595566619057/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (113664022461803/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-46317716125010137/127706000000000000 : ℚ), (-2749421124396757/5290000000000000 : ℚ), (-4475116459401761/5210000000000000 : ℚ)]
          pairSlope := ![(21115756900018701/19954062500000000 : ℚ), (85257311353851/66125000000000 : ℚ), (36251800721973/20351562500000 : ℚ)]
          pairLower := ![(1997/4496 : ℚ), (9/16 : ℚ), (431/648 : ℚ)]
          pairUpper := ![(611/864 : ℚ), (571/780 : ℚ), (18481/20736 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885635118197/2500000000000 : ℚ),(3542540472789/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322909154721/625000000000 : ℚ),(5166546475537/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134176778139/1250000000000 : ℚ),(1073414225113/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1629113081987/5000000000000 : ℚ),(130329046559/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(771312788347/2000000000000 : ℚ),(482070492717/1250000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(7286204021971/10000000000000 : ℚ),(1821551005493/2500000000000 : ℚ)⟩] }
      )
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-166175684905241/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (344060412153489/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3346038076234173399/5916355000000000000 : ℚ), (-56336164328602177/71915000000000000 : ℚ), (-35188897075335239/33430000000000000 : ℚ)]
            pairSlope := ![(102127272811741199/73954437500000000 : ℚ), (4788852876620943/2876600000000000 : ℚ), (65694999828681/32646484375000 : ℚ)]
            pairLower := ![(5065/8992 : ℚ), (485/694 : ℚ), (5251/6912 : ℚ)]
            pairUpper := ![(3779/4840 : ℚ), (157/195 : ℚ), (2387/2592 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(488752014427/1000000000000 : ℚ),(4887520144271/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6371489113953/10000000000000 : ℚ),(3185744556977/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1061506146693/5000000000000 : ℚ),(2123012293387/10000000000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(476127624741/1000000000000 : ℚ),(4761276247411/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1025333453717/2000000000000 : ℚ),(2563333634293/5000000000000 : ℚ)⟩, ⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩, ⟨(4002736884907/5000000000000 : ℚ),(1601094753963/2000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-67524126810739/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (27665339408157/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3377010701160758717/5916355000000000000 : ℚ), (-114347079959681373/143830000000000000 : ℚ), (-35911336761167433/33430000000000000 : ℚ)]
            pairSlope := ![(102026024937366123/73954437500000000 : ℚ), (12022511443550751/7191500000000000 : ℚ), (53075539976517/26117187500000 : ℚ)]
            pairLower := ![(5065/8992 : ℚ), (485/694 : ℚ), (5251/6912 : ℚ)]
            pairUpper := ![(3779/4840 : ℚ), (157/195 : ℚ), (2387/2592 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4823151915051/10000000000000 : ℚ),(1205787978763/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6287577138217/10000000000000 : ℚ),(3143788569109/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(206294983137/1000000000000 : ℚ),(2062949831371/10000000000000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(4696294186103/10000000000000 : ℚ),(587036773263/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(5063627015493/10000000000000 : ℚ),(2531813507747/5000000000000 : ℚ)⟩, ⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩, ⟨(3892852581/4882812500 : ℚ),(7972562085889/10000000000000 : ℚ)⟩] }
        )
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-147042211011801/200000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (63711134939097/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-128405090999852373/241370000000000000 : ℚ), (-9572834665891701/13850000000000000 : ℚ), (-12775963609253809/13690000000000000 : ℚ)]
              pairSlope := ![(994099204035531/754281250000000 : ℚ), (667352806050461/432812500000000 : ℚ), (24887238821433/13369140625000 : ℚ)]
              pairLower := ![(1003/1760 : ℚ), (21/32 : ℚ), (955/1296 : ℚ)]
              pairUpper := ![(479/648 : ℚ), (271/347 : ℚ), (1001/1152 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(432477091211/1000000000000 : ℚ),(4324770912111/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5899179161027/10000000000000 : ℚ),(1474794790257/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(273866132671/1250000000000 : ℚ),(2190929061369/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(2192530297939/5000000000000 : ℚ),(4385060595879/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(88447052789/200000000000 : ℚ),(4422352639451/10000000000000 : ℚ)⟩, ⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩, ⟨(3421529745911/5000000000000 : ℚ),(6843059491823/10000000000000 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-59614199839429/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (25556586054417/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-129418274436268877/241370000000000000 : ℚ), (-9693191361650667/13850000000000000 : ℚ), (-6504246423853139/6845000000000000 : ℚ)]
              pairSlope := ![(1983230885107791/1508562500000000 : ℚ), (167169062311253/108203125000000 : ℚ), (100299473415657/53476562500000 : ℚ)]
              pairLower := ![(1003/1760 : ℚ), (21/32 : ℚ), (955/1296 : ℚ)]
              pairUpper := ![(479/648 : ℚ), (271/347 : ℚ), (1001/1152 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2129078565693/5000000000000 : ℚ),(4258157131387/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5808315012367/10000000000000 : ℚ),(363019688273/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2130186996817/10000000000000 : ℚ),(1065093498409/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(4318625229977/10000000000000 : ℚ),(2159312614989/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2178017676359/5000000000000 : ℚ),(4356035352719/10000000000000 : ℚ)⟩, ⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩, ⟨(6795155437771/10000000000000 : ℚ),(1698788859443/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-172115268061197/200000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (70350592871547/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-38794561412152349/58090000000000000 : ℚ), (-9572834665891701/13850000000000000 : ℚ), (-111820189072271/100000000000000 : ℚ)]
              pairSlope := ![(171786525635043/113457031250000 : ℚ), (667352806050461/432812500000000 : ℚ), (61788664382319/29687500000000 : ℚ)]
              pairLower := ![(893/1408 : ℚ), (21/32 : ℚ), (1387/1728 : ℚ)]
              pairUpper := ![(85/108 : ℚ), (271/347 : ℚ), (1577/1728 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(632776720813/1250000000000 : ℚ),(1012442753301/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3256971892201/5000000000000 : ℚ),(6513943784403/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1462317829971/5000000000000 : ℚ),(2924635659943/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(552380516651/1000000000000 : ℚ),(5523805166511/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2619129450409/5000000000000 : ℚ),(5238258900819/10000000000000 : ℚ)⟩, ⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩, ⟨(7812274217707/10000000000000 : ℚ),(1953068554427/2500000000000 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-69983126374697/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (28302285425601/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-39260984364727287/58090000000000000 : ℚ), (-9693191361650667/13850000000000000 : ℚ), (-22846057616643/20000000000000 : ℚ)]
              pairSlope := ![(137636164246383/90765625000000 : ℚ), (167169062311253/108203125000000 : ℚ), (2498269883049/1187500000000 : ℚ)]
              pairLower := ![(893/1408 : ℚ), (21/32 : ℚ), (1387/1728 : ℚ)]
              pairUpper := ![(85/108 : ℚ), (271/347 : ℚ), (1577/1728 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(624849342631/1250000000000 : ℚ),(4998794741049/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6432337596727/10000000000000 : ℚ),(804042199591/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2858802881861/10000000000000 : ℚ),(1429401440931/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1092685006161/2000000000000 : ℚ),(2731712515403/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(646988753007/1250000000000 : ℚ),(5175910024057/10000000000000 : ℚ)⟩, ⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩, ⟨(194415947137/250000000000 : ℚ),(7776637885481/10000000000000 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 2 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-149263956579551/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (321577812389493/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-342203442518360267/1003745000000000000 : ℚ), (-1232660904895069/2755000000000000 : ℚ), (-101497975486439/80078125000000 : ℚ)]
        pairSlope := ![(27063195192358493/25093625000000000 : ℚ), (164446614989007/137750000000000 : ℚ), (181576100486439/80078125000000 : ℚ)]
        pairLower := ![(739/1904 : ℚ), (20/39 : ℚ), (4159/5184 : ℚ)]
        pairUpper := ![(429/562 : ℚ), (49/68 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(878023273997/2000000000000 : ℚ),(2195058184993/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5955144673879/10000000000000 : ℚ),(148878616847/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(388337418309/5000000000000 : ℚ),(776674836619/10000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(5516639494161/10000000000000 : ℚ),(2758319747081/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-60531753355567/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (129031035703757/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-342817181606096003/1003745000000000000 : ℚ), (-123874853354011/275500000000000 : ℚ), (-207891021452239/160156250000000 : ℚ)]
        pairSlope := ![(134353224994041361/125468125000000000 : ℚ), (204483229079337/172187500000000 : ℚ), (368047271452239/160156250000000 : ℚ)]
        pairLower := ![(739/1904 : ℚ), (20/39 : ℚ), (4159/5184 : ℚ)]
        pairUpper := ![(429/562 : ℚ), (49/68 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4323696668253/10000000000000 : ℚ),(2161848334127/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5865047077443/10000000000000 : ℚ),(1466261769361/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(370389028557/5000000000000 : ℚ),(148155611423/2000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(34101290783/62500000000 : ℚ),(5456206525281/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 1 (5/8 : ℚ)
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-192088348911953/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (376928981185257/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-38135004593194817/64079000000000000 : ℚ), (-268039924435190807/361190000000000000 : ℚ), (-5103482232203/3583984375000 : ℚ)]
            pairSlope := ![(28585488757340037/20024687500000000 : ℚ), (36276846091703273/22574375000000000 : ℚ), (8687466607203/3583984375000 : ℚ)]
            pairLower := ![(311/544 : ℚ), (300/433 : ℚ), (18167/20736 : ℚ)]
            pairUpper := ![(829/1038 : ℚ), (743/952 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2824828660469/5000000000000 : ℚ),(5649657320939/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1396033263649/2000000000000 : ℚ),(3490083159123/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1104856882859/5000000000000 : ℚ),(2209713765719/10000000000000 : ℚ)⟩, ⟨(1856436385823/5000000000000 : ℚ),(3712872771647/10000000000000 : ℚ)⟩, ⟨(1399385024687/2000000000000 : ℚ),(1749231280859/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-78263264479159/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (151948447946053/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-385254639735741301/640790000000000000 : ℚ), (-271742446582353491/361190000000000000 : ℚ), (-73316594763859/50175781250000 : ℚ)]
            pairSlope := ![(28585526929255467/20024687500000000 : ℚ), (4548863481933421/2821796875000000 : ℚ), (123492376013859/50175781250000 : ℚ)]
            pairLower := ![(311/544 : ℚ), (300/433 : ℚ), (18167/20736 : ℚ)]
            pairUpper := ![(829/1038 : ℚ), (743/952 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5590233177081/10000000000000 : ℚ),(2795116588541/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6906747633911/10000000000000 : ℚ),(863343454239/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2148790600839/10000000000000 : ℚ),(53719765021/250000000000 : ℚ)⟩, ⟨(364537101001/1000000000000 : ℚ),(3645371010011/10000000000000 : ℚ)⟩, ⟨(6950805530521/10000000000000 : ℚ),(3475402765261/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-8913157056417/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (413858705997159/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2979028999746593159/3756905000000000000 : ℚ), (-7799008213114503/8417000000000000 : ℚ), (-58414700877019/39423828125000 : ℚ)]
            pairSlope := ![(24845450531522061/14675410156250000 : ℚ), (38857569583405363/21042500000000000 : ℚ), (97838529002019/39423828125000 : ℚ)]
            pairLower := ![(5053/7616 : ℚ), (657/866 : ℚ), (37435/41472 : ℚ)]
            pairUpper := ![(443/519 : ℚ), (100/119 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3276895976623/5000000000000 : ℚ),(6553791953247/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3832025055529/5000000000000 : ℚ),(7664050111059/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3303089791297/10000000000000 : ℚ),(1651544895649/5000000000000 : ℚ)⟩, ⟨(4743819864671/10000000000000 : ℚ),(148244370771/312500000000 : ℚ)⟩, ⟨(7584233851801/10000000000000 : ℚ),(3792116925901/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1304272057941/2000000000000 : ℚ),(3260680144853/5000000000000 : ℚ)⟩, ⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-18207587172689/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (167294911793339/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6049476949193123519/7513810000000000000 : ℚ), (-79391431884275483/84170000000000000 : ℚ), (-10906097816113/7167968750000 : ℚ)]
            pairSlope := ![(199729773727985403/117403281250000000 : ℚ), (19569447555924861/10521250000000000 : ℚ), (18074066566113/7167968750000 : ℚ)]
            pairLower := ![(5053/7616 : ℚ), (657/866 : ℚ), (37435/41472 : ℚ)]
            pairUpper := ![(443/519 : ℚ), (100/119 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650270970453/1000000000000 : ℚ),(6502709704531/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(950539271553/1250000000000 : ℚ),(304172566897/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3236022241281/10000000000000 : ℚ),(1618011120641/5000000000000 : ℚ)⟩, ⟨(584844723791/1250000000000 : ℚ),(4678757790329/10000000000000 : ℚ)⟩, ⟨(1886374283249/2500000000000 : ℚ),(7545497132997/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1617484105551/2500000000000 : ℚ),(1293987284441/2000000000000 : ℚ)⟩, ⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-188743396228909/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (372782849438421/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-370722981770840339/583365000000000000 : ℚ), (-28105485828317103/42085000000000000 : ℚ), (-156137591708053/112109375000000 : ℚ)]
            pairSlope := ![(162487904297792273/109380937500000000 : ℚ), (6336147883886067/4208500000000000 : ℚ), (268246966708053/112109375000000 : ℚ)]
            pairLower := ![(3261/5536 : ℚ), (257/390 : ℚ), (8933/10368 : ℚ)]
            pairUpper := ![(915/1124 : ℚ), (657/866 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(693909544959/1250000000000 : ℚ),(5551276359673/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6903386100711/10000000000000 : ℚ),(862923262589/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(598904733433/2500000000000 : ℚ),(2395618933733/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(3344154526493/5000000000000 : ℚ),(6688309052987/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(4743819864671/10000000000000 : ℚ),(148244370771/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-76875405270787/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (150228170664341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-29996727361213301/46669200000000000 : ℚ), (-56878089800219447/84170000000000000 : ℚ), (-22879699717321/16015625000000 : ℚ)]
            pairSlope := ![(10167162062025067/6836308593750000 : ℚ), (793002873945477/526062500000000 : ℚ), (38895324717321/16015625000000 : ℚ)]
            pairLower := ![(3261/5536 : ℚ), (257/390 : ℚ), (8933/10368 : ℚ)]
            pairUpper := ![(915/1124 : ℚ), (657/866 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5491100376483/10000000000000 : ℚ),(1372775094121/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1365710642403/2000000000000 : ℚ),(426784575751/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(233305766269/1000000000000 : ℚ),(2333057662691/10000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(414917227607/625000000000 : ℚ),(6638675641713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(584844723791/1250000000000 : ℚ),(4678757790329/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-220033362213131/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (410581914633837/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-537960038781141959/648710000000000000 : ℚ), (-134359338706756977/156085000000000000 : ℚ), (-64162204406789/44042968750000 : ℚ)]
            pairSlope := ![(52913438641814381/30408281250000000 : ℚ), (13769434698096909/7804250000000000 : ℚ), (108205173156789/44042968750000 : ℚ)]
            pairLower := ![(7497/11072 : ℚ), (571/780 : ℚ), (18481/20736 : ℚ)]
            pairUpper := ![(243/281 : ℚ), (357/433 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1294313895371/2000000000000 : ℚ),(808946184607/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1520673757903/2000000000000 : ℚ),(1900842197379/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3489682142563/10000000000000 : ℚ),(872420535641/2500000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(7328267329461/10000000000000 : ℚ),(3664133664731/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩, ⟨(5938638142757/10000000000000 : ℚ),(2969319071379/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-89874778236093/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (165931528858337/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-546656375837702121/648710000000000000 : ℚ), (-273180142084068847/312170000000000000 : ℚ), (-32932884180067/22021484375000 : ℚ)]
            pairSlope := ![(159638676580453979/91224843750000000 : ℚ), (13850730494331783/7804250000000000 : ℚ), (54954368555067/22021484375000 : ℚ)]
            pairLower := ![(7497/11072 : ℚ), (571/780 : ℚ), (18481/20736 : ℚ)]
            pairUpper := ![(243/281 : ℚ), (357/433 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3209813508431/5000000000000 : ℚ),(6419627016863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7542342220833/10000000000000 : ℚ),(3771171110417/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3422306820177/10000000000000 : ℚ),(1711153410089/5000000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(7286204021971/10000000000000 : ℚ),(1821551005493/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩, ⟨(735200666931/1250000000000 : ℚ),(5881605335449/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-37324709065077/40000000000000 : ℚ), (-17/10 : ℚ), (-122570691362487/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (370141160771529/200000000000000 : ℚ), (27/10 : ℚ), (284059769865021/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-357473392416604591/1009105000000000000 : ℚ), (-4568640029223/17304687500000 : ℚ), (-12576129074052653/11750000000000000 : ℚ)]
          pairSlope := ![(33371361042612633/31534531250000000 : ℚ), (98873891905191/110750000000000 : ℚ), (46704155762709/22949218750000 : ℚ)]
          pairLower := ![(1951/4496 : ℚ), (3/8 : ℚ), (493/648 : ℚ)]
          pairUpper := ![(1843/2592 : ℚ), (257/390 : ℚ), (19301/20736 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3605020334189/10000000000000 : ℚ),(360502033419/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(6854465940213/10000000000000 : ℚ),(3427232970107/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5260366108611/10000000000000 : ℚ),(1315091527153/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1049696164789/10000000000000 : ℚ),(104969616479/1000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1195017251449/2500000000000 : ℚ),(4780069005797/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(796404872299/2000000000000 : ℚ),(497753045187/1250000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(823963609933/1000000000000 : ℚ),(8239636099331/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-75996090100837/80000000000000 : ℚ), (-7/4 : ℚ), (-49525667974493/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (29826479404029/16000000000000 : ℚ), (11/4 : ℚ), (4542482162339/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-715892808894201679/2018210000000000000 : ℚ), (-233047963033213/886000000000000 : ℚ), (-1604818748456213/1468750000000000 : ℚ)]
          pairSlope := ![(6618712500828063/6306906250000000 : ℚ), (97584733693083/110750000000000 : ℚ), (94364178107499/45898437500000 : ℚ)]
          pairLower := ![(1951/4496 : ℚ), (3/8 : ℚ), (493/648 : ℚ)]
          pairUpper := ![(1843/2592 : ℚ), (257/390 : ℚ), (19301/20736 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1768773856231/5000000000000 : ℚ),(3537547712463/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(6778745319097/10000000000000 : ℚ),(3389372659549/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322619471757/625000000000 : ℚ),(5161911548113/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25169533569/250000000000 : ℚ),(1006781342761/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(4715174413703/10000000000000 : ℚ),(589396801713/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(391469949259/1000000000000 : ℚ),(3914699492591/10000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(205253599331/250000000000 : ℚ),(8210143973241/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-162360895543229/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (339065994669417/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1005717697717011039/1797730000000000000 : ℚ), (-4568640029223/17304687500000 : ℚ), (-34711559770363/24218750000000 : ℚ)]
          pairSlope := ![(77561459742287817/56179062500000000 : ℚ), (98873891905191/110750000000000 : ℚ), (58930309770363/24218750000000 : ℚ)]
          pairLower := ![(4927/8992 : ℚ), (3/8 : ℚ), (1141/1296 : ℚ)]
          pairUpper := ![(515/648 : ℚ), (257/390 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74614382143/156250000000 : ℚ),(4775320457153/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1255799980257/2000000000000 : ℚ),(3139499950643/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1970429554799/10000000000000 : ℚ),(4926073887/25000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(7089861245907/10000000000000 : ℚ),(1772465311477/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-65945650867163/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (136260117559621/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-507502215318520149/898865000000000000 : ℚ), (-233047963033213/886000000000000 : ℚ), (-142492127072869/96875000000000 : ℚ)]
          pairSlope := ![(968655675614949/702238281250000 : ℚ), (97584733693083/110750000000000 : ℚ), (239367127072869/96875000000000 : ℚ)]
          pairLower := ![(4927/8992 : ℚ), (3/8 : ℚ), (1141/1296 : ℚ)]
          pairUpper := ![(515/648 : ℚ), (257/390 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4710403633367/10000000000000 : ℚ),(588800454171/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1238728341451/2000000000000 : ℚ),(774205213407/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1912041112253/10000000000000 : ℚ),(956020556127/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(140897005661/200000000000 : ℚ),(7044850283051/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-185435356583177/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (368655619316499/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-741900532966886177/1105410000000000000 : ℚ), (-181798053088767001/312170000000000000 : ℚ), (-28111977834439/20644531250000 : ℚ)]
            pairSlope := ![(1326255284098019/863601562500000 : ℚ), (21602084197130541/15608500000000000 : ℚ), (48756509084439/20644531250000 : ℚ)]
            pairLower := ![(5429/8992 : ℚ), (214/347 : ℚ), (5855/6912 : ℚ)]
            pairUpper := ![(91/110 : ℚ), (571/780 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2726990537987/5000000000000 : ℚ),(218159243039/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1706738978317/2500000000000 : ℚ),(6826955913269/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1280270007721/5000000000000 : ℚ),(2560540015443/10000000000000 : ℚ)⟩, ⟨(1355806183983/5000000000000 : ℚ),(2711612367967/10000000000000 : ℚ)⟩, ⟨(1277681346897/2000000000000 : ℚ),(3194203367243/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-15100661918837/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (148516294689103/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-187778455482020521/276352500000000000 : ℚ), (-183499809228274497/312170000000000000 : ℚ), (-8235622362659/5898437500000 : ℚ)]
            pairSlope := ![(5316209777135521/3454406250000000 : ℚ), (2697023039218677/1951062500000000 : ℚ), (14134059862659/5898437500000 : ℚ)]
            pairLower := ![(5429/8992 : ℚ), (214/347 : ℚ), (5855/6912 : ℚ)]
            pairUpper := ![(91/110 : ℚ), (571/780 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134827338561/250000000000 : ℚ),(5393093542441/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3375370333843/5000000000000 : ℚ),(6750740667687/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(499349638833/2000000000000 : ℚ),(1248374097083/5000000000000 : ℚ)⟩, ⟨(1323432590839/5000000000000 : ℚ),(2646865181679/10000000000000 : ℚ)⟩, ⟨(79195176371/125000000000 : ℚ),(6335614109681/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-217259983971339/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (407315856345669/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-347949449759083877/404122200000000000 : ℚ), (-56336164328602177/71915000000000000 : ℚ), (-46457745626507/32441406250000 : ℚ)]
            pairSlope := ![(56218981756274513/31572046875000000 : ℚ), (4788852876620943/2876600000000000 : ℚ), (78899151876507/32441406250000 : ℚ)]
            pairLower := ![(12385/17984 : ℚ), (485/694 : ℚ), (12163/13824 : ℚ)]
            pairUpper := ![(529/605 : ℚ), (157/195 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6389999528567/10000000000000 : ℚ),(798749941071/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7542886228623/10000000000000 : ℚ),(471430389289/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3652802875199/10000000000000 : ℚ),(2283001797/6250000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(3538904594879/5000000000000 : ℚ),(7077809189759/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(278388181609/400000000000 : ℚ),(3479852270113/5000000000000 : ℚ)⟩, ⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-88721121962967/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (32914586016367/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-589690619935151297/673537000000000000 : ℚ), (-114347079959681373/143830000000000000 : ℚ), (-23838479163187/16220703125000 : ℚ)]
            pairSlope := ![(18858299549982189/10524015625000000 : ℚ), (12022511443550751/7191500000000000 : ℚ), (40059182288187/16220703125000 : ℚ)]
            pairLower := ![(12385/17984 : ℚ), (485/694 : ℚ), (12163/13824 : ℚ)]
            pairUpper := ![(529/605 : ℚ), (157/195 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6337222997353/10000000000000 : ℚ),(3168611498677/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(467536733187/625000000000 : ℚ),(7480587730993/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3585310077639/10000000000000 : ℚ),(89632751941/250000000000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(7032653163837/10000000000000 : ℚ),(3516326581919/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6913147414773/10000000000000 : ℚ),(3456573707387/5000000000000 : ℚ)⟩, ⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-182164061143541/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (364547327991849/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2450842392248827033/3486970000000000000 : ℚ), (-3662139685715291/7570000000000000 : ℚ), (-45127168404713/33906250000000 : ℚ)]
            pairSlope := ![(1376990210784771/871742500000000 : ℚ), (116961557332881/94625000000000 : ℚ), (79033418404713/33906250000000 : ℚ)]
            pairLower := ![(11933/19360 : ℚ), (9/16 : ℚ), (1079/1296 : ℚ)]
            pairUpper := ![(1087/1296 : ℚ), (485/694 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(267888325211/500000000000 : ℚ),(5357766504221/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6750876444293/10000000000000 : ℚ),(3375438222147/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(541513854377/2000000000000 : ℚ),(1353784635943/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(6097115140507/10000000000000 : ℚ),(1524278785127/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(19437315613/31250000000 : ℚ),(6219940996161/10000000000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-74146900213579/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (5872513351463/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2483339187618600729/3486970000000000000 : ℚ), (-3684116490278377/7570000000000000 : ℚ), (-92506502759731/67812500000000 : ℚ)]
            pairSlope := ![(34525423092214791/21793562500000000 : ℚ), (582204609001859/473125000000000 : ℚ), (160319002759731/67812500000000 : ℚ)]
            pairLower := ![(11933/19360 : ℚ), (9/16 : ℚ), (1079/1296 : ℚ)]
            pairUpper := ![(1087/1296 : ℚ), (485/694 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5296207158111/10000000000000 : ℚ),(165506473691/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3336655313331/5000000000000 : ℚ),(6673310626663/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2642845596761/10000000000000 : ℚ),(1321422798381/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(6041506104697/10000000000000 : ℚ),(3020753052349/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(770686062469/1250000000000 : ℚ),(6165488499753/10000000000000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-214508718844877/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (16162421850819/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-233348467541437499/262505000000000000 : ℚ), (-9572834665891701/13850000000000000 : ℚ), (-149979890503739/106562500000000 : ℚ)]
            pairSlope := ![(2979334660363281/1640656250000000 : ℚ), (667352806050461/432812500000000 : ℚ), (256542390503739/106562500000000 : ℚ)]
            pairLower := ![(2459/3520 : ℚ), (21/32 : ℚ), (2251/2592 : ℚ)]
            pairUpper := ![(143/162 : ℚ), (271/347 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(788634995753/1250000000000 : ℚ),(252363198641/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(935325338589/1250000000000 : ℚ),(7482602708713/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(379649503459/1000000000000 : ℚ),(3796495034591/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(341640499689/500000000000 : ℚ),(6832809993781/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-87576933625269/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (163219121086109/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-474837915892563907/525010000000000000 : ℚ), (-9693191361650667/13850000000000000 : ℚ), (-153869562067367/106562500000000 : ℚ)]
            pairSlope := ![(1499951560166037/820328125000000 : ℚ), (167169062311253/108203125000000 : ℚ), (260432062067367/106562500000000 : ℚ)]
            pairLower := ![(2459/3520 : ℚ), (21/32 : ℚ), (2251/2592 : ℚ)]
            pairUpper := ![(143/162 : ℚ), (271/347 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3127747629473/5000000000000 : ℚ),(6255495258947/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7419050958459/10000000000000 : ℚ),(370952547923/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1864505349749/5000000000000 : ℚ),(3729010699499/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(848098669649/1250000000000 : ℚ),(6784789357193/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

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
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesFirstPart001
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfEta19FacesFirstPart001.checkedPacket

#print axioms solution
