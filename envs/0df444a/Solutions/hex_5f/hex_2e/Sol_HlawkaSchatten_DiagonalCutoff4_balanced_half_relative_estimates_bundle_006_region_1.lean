-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_006_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:38:32.363448+00:00
-- url     : https://prove2.me/submissions/7adc529a-249f-4e89-8351-d4944b1a8654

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
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree

namespace HlawkaDualHalfRangeTree

structure Exponents where
  lowerNum : ℕ
  lowerDen : ℕ
  upperNum : ℕ
  upperDen : ℕ

def Exponents.lower (t : Exponents) : ℚ := (t.lowerNum:ℚ)/t.lowerDen
def Exponents.upper (t : Exponents) : ℚ := (t.upperNum:ℚ)/t.upperDen
def Exponents.error (t : Exponents) : ℚ := (t.upper-t.lower)^2/50

structure Exponents.Valid (t : Exponents) : Prop where
  lowerDen_pos : 0<t.lowerDen
  upperDen_pos : 0<t.upperDen
  lower_ge_one : t.lowerDen≤t.lowerNum
  upper_ge_one : t.upperDen≤t.upperNum
  start : (27/10:ℚ)≤t.lower
  order : t.lower<t.upper

theorem covered_range_split {p₀ p₁ e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  rw [realVector_update] at hL hU
  intro p hp u hu
  rcases le_total (u axis) (midpoint:ℝ) with lower|upper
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

def check (t : Exponents) (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper => decide (RationalCube e lo hi) &&
    decide (lower.valid t.lowerNum t.lowerDen e c t.error lo hi) &&
    decide (upper.valid t.upperNum t.upperDen e c t.error lo hi)
  | .split axis midpoint lower upper =>
    check t e c lo (Function.update hi axis midpoint) lower && check t e c (Function.update lo axis midpoint) hi upper

theorem sound_checked {t : Exponents} {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (ht : t.Valid) (hc : (c:ℝ) ∈ Icc 0 1) (h : check t e c lo hi tree=true) :
    CoveredRange (t.lower:ℝ) (t.upper:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨normal,checkLow,checkHigh⟩ := h
    have low := EndpointData.sound ht.lowerDen_pos ht.lower_ge_one checkLow
    have high := EndpointData.sound ht.upperDen_pos ht.upper_ge_one checkHigh
    have hp : (27/10:ℝ)≤(t.lower:ℝ) := by
      have bound := (Rat.cast_le.mpr ht.start : (((27/10:ℚ):ℝ))≤(t.lower:ℝ))
      simpa only [show (((27/10:ℚ):ℝ))=(27/10:ℝ) by norm_num] using bound
    have range : (t.lower:ℝ)<(t.upper:ℝ) := by exact_mod_cast ht.order
    have error : (t.error:ℝ)=((t.upper:ℝ)-(t.lower:ℝ))^2/50 := by simp [Exponents.error]
    have p₀ : ((t.lowerNum:ℝ)/t.lowerDen)=(t.lower:ℝ) := by simp [Exponents.lower]
    have p₁ : ((t.upperNum:ℝ)/t.upperDen)=(t.upper:ℝ) := by simp [Exponents.upper]
    rw [error,p₀] at low
    rw [error,p₁] at high
    exact covered_closed_range hp range hc (normalized_of_rational normal) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    exact covered_range_split axis (ihL hL) (ihU hU)


end HlawkaDualHalfRangeTree
end

section
namespace HlawkaHalfEta30HigherFacesThirdPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree HlawkaDualHalfRangeTree

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/10 : ℚ)
private def reserve : ℚ := (27/200 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def span : Exponents := ⟨11,4,16,5⟩
private theorem spanValid : span.Valid := by
  constructor <;> norm_num [span,Exponents.lower,Exponents.upper]
private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-1442972027501/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (-2393760959887/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11069515240159/21250000000000 : ℚ), (2598641600477/370000000000000 : ℚ), (56551387782343/2390000000000000 : ℚ)]
          pairSlope := ![(-32319515240159/21250000000000 : ℚ), (369261149397/23125000000000 : ℚ), (4945665824883/37343750000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-1/7 : ℚ), (-1/7 : ℚ)]
          pairUpper := ![(-11/28 : ℚ), (3/16 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51534715267/5000000000000 : ℚ),(20613886107/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17001143181/312500000000 : ℚ),(544036581793/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-1988459844451/5000000000000 : ℚ), (-11/5 : ℚ), (-16759010821/1562500000000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (-6170251153687/6250000000000 : ℚ), (16/5 : ℚ), (-102935195233/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-5994784643959/10625000000000 : ℚ), (146184553239/46250000000000 : ℚ), (876657380757/59750000000000 : ℚ)]
          pairSlope := ![(-16619784643959/10625000000000 : ℚ), (19185507159/2312500000000 : ℚ), (829739252307/9335937500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-1/7 : ℚ), (-1/7 : ℚ)]
          pairUpper := ![(-11/28 : ℚ), (3/16 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(1807690767681/10000000000000 : ℚ),(903845383841/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48753486023/10000000000000 : ℚ),(6094185753/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(3085125576843/10000000000000 : ℚ),(771281394211/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128668994041/5000000000000 : ℚ),(257337988083/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-1963236539/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (-499862033121/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-43483493963607/350000000000000 : ℚ), (2598641600477/370000000000000 : ℚ), (-69999086433011/1010000000000000 : ℚ)]
          pairSlope := ![(-2543230636579/3125000000000 : ℚ), (369261149397/23125000000000 : ℚ), (16360031233329/31562500000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-1/7 : ℚ), (1/7 : ℚ)]
          pairUpper := ![(-9/56 : ℚ), (3/16 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140231181/2000000000000 : ℚ),(350577953/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4544200301/2000000000000 : ℚ),(11360500753/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-86045336051/25000000000000 : ℚ), (-11/5 : ℚ), (-1612246677/50000000000000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (-9423574771/250000000000 : ℚ), (16/5 : ℚ), (-9499082789/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-40332475265689/350000000000000 : ℚ), (146184553239/46250000000000 : ℚ), (-7215390766761/126250000000000 : ℚ)]
          pairSlope := ![(-4593381461591/6250000000000 : ℚ), (19185507159/2312500000000 : ℚ), (13063405157229/31562500000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-1/7 : ℚ), (1/7 : ℚ)]
          pairUpper := ![(-9/56 : ℚ), (3/16 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73283939/5000000000000 : ℚ),(146567879/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(117794684637/10000000000000 : ℚ),(58897342319/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2374770697/5000000000000 : ℚ),(949908279/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(28798796817/10000000000000 : ℚ),(14399398409/5000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(942978078481/5000000000000 : ℚ),(1885956156963/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-52147097097/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (1446760841317/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5368251211699/155000000000000 : ℚ), (-74926625603/5000000000000 : ℚ), (-13630104007377/515000000000000 : ℚ)]
          pairSlope := ![(-19171305446503/38750000000000 : ℚ), (137289759411/625000000000 : ℚ), (12244001483651/32187500000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/14 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-1/14 : ℚ), (3/8 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(465599081/1250000000000 : ℚ),(3724792649/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65761856423/10000000000000 : ℚ),(8220232053/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-1437359454253/50000000000000 : ℚ), (-11/5 : ℚ), (-11256474809/50000000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (-1013674987009/6250000000000 : ℚ), (16/5 : ℚ), (7226727393/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-8814231994217/310000000000000 : ℚ), (-1688499515671/170000000000000 : ℚ), (-20882796857293/1030000000000000 : ℚ)]
          pairSlope := ![(-15541530552611/38750000000000 : ℚ), (3018829557793/21250000000000 : ℚ), (4616548626893/16093750000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/14 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-1/14 : ℚ), (3/8 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(65334520647/5000000000000 : ℚ),(26133808259/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102331589/1000000000000 : ℚ),(1023315891/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(1979833959/39062500000 : ℚ),(101367498701/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9033409241/5000000000000 : ℚ),(18066818483/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-52017508159/3200000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (11202302154571/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5803873141149/250000000000000 : ℚ), (-74926625603/5000000000000 : ℚ), (-18462451122687/86000000000000 : ℚ)]
          pairSlope := ![(-1536039792007/7812500000000 : ℚ), (137289759411/625000000000 : ℚ), (11171035624399/13437500000000 : ℚ)]
          pairLower := ![(-101/224 : ℚ), (1/14 : ℚ), (17/56 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (3/8 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3715536297/400000000000 : ℚ),(46444203713/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3182472203/62500000000 : ℚ),(509195552481/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1118669319889/10000000000000 : ℚ),(111866931989/1000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-72935591561/50000000000000 : ℚ), (-11/5 : ℚ), (-95031768123/10000000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (130570010041/6250000000000 : ℚ), (16/5 : ℚ), (94717277161/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(122220429383/7812500000000 : ℚ), (-1688499515671/170000000000000 : ℚ), (-85534828332193/430000000000000 : ℚ)]
          pairSlope := ![(-1083350801183/7812500000000 : ℚ), (3018829557793/21250000000000 : ℚ), (19561404508611/26875000000000 : ℚ)]
          pairLower := ![(-101/224 : ℚ), (1/14 : ℚ), (17/56 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (3/8 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10799064559/2500000000000 : ℚ),(43196258237/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(3264250251/500000000000 : ℚ),(65285005021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118396596451/5000000000000 : ℚ),(236793192903/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(195422581573/2500000000000 : ℚ),(781690326293/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7868325447/10000000000000 : ℚ),(983540681/1250000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(602979633779/2000000000000 : ℚ),(47107783889/156250000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell00Data) spanValid reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-5/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-488061388259/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (240171405727/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(220247197381/9000000000000 : ℚ), (2598641600477/370000000000000 : ℚ), (-56749060226853/137500000000000 : ℚ)]
        pairSlope := ![(-116978093477/351562500000 : ℚ), (369261149397/23125000000000 : ℚ), (10226752205467/8593750000000 : ℚ)]
        pairLower := ![(-4/7 : ℚ), (-1/7 : ℚ), (3/7 : ℚ)]
        pairUpper := ![(1/14 : ℚ), (3/16 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34861527731/10000000000000 : ℚ),(8715381933/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136461025981/5000000000000 : ℚ),(272922051963/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(972890226227/10000000000000 : ℚ),(243222556557/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      { offset := ![(-14150359602667/12500000000000 : ℚ), (-1439458432273/25000000000000 : ℚ), (-11/5 : ℚ), (-37976734061/12500000000000 : ℚ)]
        slope := ![(-12666056147839/6250000000000 : ℚ), (1634152366561/6250000000000 : ℚ), (16/5 : ℚ), (216225608431/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(842756910271/45000000000000 : ℚ), (146184553239/46250000000000 : ℚ), (-230405441403849/550000000000000 : ℚ)]
        pairSlope := ![(-11663161767719/45000000000000 : ℚ), (19185507159/2312500000000 : ℚ), (9732595819219/8593750000000 : ℚ)]
        pairLower := ![(-4/7 : ℚ), (-1/7 : ℚ), (3/7 : ℚ)]
        pairUpper := ![(1/14 : ℚ), (3/16 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(261719714957/10000000000000 : ℚ),(130859857479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(552388859/400000000000 : ℚ),(3452430369/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(10213452291/125000000000 : ℚ),(817076183281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21622560843/2000000000000 : ℚ),(13514100527/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1668315728341/10000000000000 : ℚ),(834157864171/5000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(10382317673/156250000000 : ℚ),(664468331073/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(4835580825023/10000000000000 : ℚ),(75555950391/156250000000 : ℚ)⟩] }
    )
    (.split 0 (1/2 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-4371520340247/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (24231487186797/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1063607207219/70000000000000 : ℚ), (44087468689/12500000000000 : ℚ), (-745389880058479/790000000000000 : ℚ)]
            pairSlope := ![(-120797219157/4375000000000 : ℚ), (13521598961/390625000000 : ℚ), (11577957998131/6171875000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (-1/13 : ℚ), (5/7 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (3/16 : ℚ), (57/64 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312251452873/10000000000000 : ℚ),(156125726437/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1101431235763/10000000000000 : ℚ),(275357808941/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
          { offset := ![(-14150359602667/12500000000000 : ℚ), (-29124753001429/50000000000000 : ℚ), (-11/5 : ℚ), (-1947795412219/50000000000000 : ℚ)]
            slope := ![(-12666056147839/6250000000000 : ℚ), (8021448917011/6250000000000 : ℚ), (16/5 : ℚ), (1249204585917/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(543899220621/70000000000000 : ℚ), (215222803701/137500000000000 : ℚ), (-849437691147789/790000000000000 : ℚ)]
            pairSlope := ![(-71252069173/4375000000000 : ℚ), (288848267071/17187500000000 : ℚ), (12234708731931/6171875000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (-1/13 : ℚ), (5/7 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (3/16 : ℚ), (57/64 : ℚ)]
            anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(264770481831/1000000000000 : ℚ),(2647704818311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885361551/50000000000 : ℚ),(177072310201/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(802144891701/2000000000000 : ℚ),(2005362229253/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312301146479/5000000000000 : ℚ),(624602292959/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(2725092651/10000000000000 : ℚ),(681273163/2500000000000 : ℚ)⟩, ⟨(851785601447/2500000000000 : ℚ),(3407142405789/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(3451386736027/5000000000000 : ℚ),(1380554694411/2000000000000 : ℚ)⟩] }
        )
        (.split 2 (-13/16 : ℚ)
          (.cell
            { offset := ![(-106797254831733/80000000000000 : ℚ), (-98769108354207/80000000000000 : ℚ), (-7/4 : ℚ), (-6963346136611/80000000000000 : ℚ)]
              slope := ![(-185185387688499/80000000000000 : ℚ), (176201336158001/80000000000000 : ℚ), (11/4 : ℚ), (32586938192567/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(3086424125639/390000000000000 : ℚ), (203394773003/177500000000000 : ℚ), (-7093202697233/5000000000000 : ℚ)]
              pairSlope := ![(90268549651/2437500000000 : ℚ), (20306246779/5546875000000 : ℚ), (12093202697233/5000000000000 : ℚ)]
              pairLower := ![(-1/8 : ℚ), (-1/13 : ℚ), (6/7 : ℚ)]
              pairUpper := ![(25/112 : ℚ), (3/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(7054936311013/10000000000000 : ℚ),(3527468155507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(497381866899/10000000000000 : ℚ),(4973818669/100000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1601830328709/2000000000000 : ℚ),(4004575821773/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(740612231649/5000000000000 : ℚ),(1481224463299/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(6544799229361/10000000000000 : ℚ),(3272399614681/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3236051743/200000000000 : ℚ),(161802587151/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-80276115253441/50000000000000 : ℚ), (-4581142081599/3125000000000 : ℚ), (-11/5 : ℚ), (-104631809813/1562500000000 : ℚ)]
              slope := ![(-16105552903509/6250000000000 : ℚ), (3025899289051/1250000000000 : ℚ), (16/5 : ℚ), (1812933834227/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(147570071167/39000000000000 : ℚ), (67627679933/177500000000000 : ℚ), (-8628336992179/5000000000000 : ℚ)]
              pairSlope := ![(121644219179/6093750000000 : ℚ), (3129308871/2218750000000 : ℚ), (13628336992179/5000000000000 : ℚ)]
              pairLower := ![(-1/8 : ℚ), (-1/13 : ℚ), (6/7 : ℚ)]
              pairUpper := ![(25/112 : ℚ), (3/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩, ⟨(1332695878283/2000000000000 : ℚ),(832934923927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304383446727/10000000000000 : ℚ),(38047930841/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(4026388225877/5000000000000 : ℚ),(1610555290351/2000000000000 : ℚ)⟩, ⟨(7564748222627/10000000000000 : ℚ),(1891187055657/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(906466917113/10000000000000 : ℚ),(453233458557/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(2725092651/10000000000000 : ℚ),(681273163/2500000000000 : ℚ)⟩, ⟨(1221237886161/2000000000000 : ℚ),(3053094715403/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(82396801829/10000000000000 : ℚ),(8239680183/1000000000000 : ℚ)⟩, ⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-102424816175651/80000000000000 : ℚ), (-7/4 : ℚ), (-11353806234131/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (180324027727789/80000000000000 : ℚ), (11/4 : ℚ), (44479357767537/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(4433218563931/1930000000000000 : ℚ), (-243555083039/170000000000000 : ℚ), (-105026669299/72500000000 : ℚ)]
              pairSlope := ![(175790145461/1507812500000 : ℚ), (648835710809/10625000000000 : ℚ), (177526669299/72500000000 : ℚ)]
              pairLower := ![(-5/256 : ℚ), (5/208 : ℚ), (195/224 : ℚ)]
              pairUpper := ![(17/56 : ℚ), (3/16 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(810986159579/10000000000000 : ℚ),(40549307979/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(8196546714899/10000000000000 : ℚ),(81965467149/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2021788989433/10000000000000 : ℚ),(1010894494717/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(199300141/10000000000000 : ℚ),(99650071/5000000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(3414940452687/5000000000000 : ℚ),(54639047243/80000000000 : ℚ)⟩]
              upperPowers := ![⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-76464640365121/50000000000000 : ℚ), (-11/5 : ℚ), (-5913996384073/50000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (15575848763451/6250000000000 : ℚ), (16/5 : ℚ), (2680653924541/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(7732860762449/5790000000000000 : ℚ), (-233246243667/340000000000000 : ℚ), (-4005011345113/2265625000000 : ℚ)]
              pairSlope := ![(48207665597/706787109375 : ℚ), (612266007197/21250000000000 : ℚ), (6270636345113/2265625000000 : ℚ)]
              pairLower := ![(-5/256 : ℚ), (5/208 : ℚ), (195/224 : ℚ)]
              pairUpper := ![(17/56 : ℚ), (3/16 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(3475665471141/5000000000000 : ℚ),(6951330942283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268818017457/5000000000000 : ℚ),(107527206983/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(311516975269/400000000000 : ℚ),(3893962190863/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134032696227/1000000000000 : ℚ),(1340326962271/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(678213/200000000000 : ℚ),(33910651/10000000000000 : ℚ)⟩, ⟨(4118901/625000000000 : ℚ),(65902417/10000000000000 : ℚ)⟩, ⟨(6416779231363/10000000000000 : ℚ),(1604194807841/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-1911847720283/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (14315663578447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(9824989911309/794000000000000 : ℚ), (198244843373/50000000000000 : ℚ), (-1107960720641/1125000000000 : ℚ)]
            pairSlope := ![(-161713845503/1240625000000 : ℚ), (-8501815567/1562500000000 : ℚ), (1353712004671/703125000000 : ℚ)]
            pairLower := ![(-5/14 : ℚ), (-1/7 : ℚ), (19/26 : ℚ)]
            pairUpper := ![(11/128 : ℚ), (1/8 : ℚ), (115/128 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136560551447/10000000000000 : ℚ),(17070068931/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(325355990419/5000000000000 : ℚ),(650711980839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(147317867121/2500000000000 : ℚ),(117854293697/2000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩] }
          { offset := ![(-14150359602667/12500000000000 : ℚ), (-29124753001429/50000000000000 : ℚ), (-11/5 : ℚ), (-372014063249/25000000000000 : ℚ)]
            slope := ![(-12666056147839/6250000000000 : ℚ), (8021448917011/6250000000000 : ℚ), (16/5 : ℚ), (128919971491/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(14895897811639/1985000000000000 : ℚ), (30171812131/18750000000000 : ℚ), (-788051405314249/697500000000000 : ℚ)]
            pairSlope := ![(-256813391961/3101562500000 : ℚ), (-24043602709/9375000000000 : ℚ), (5578980972071/2724609375000 : ℚ)]
            pairLower := ![(-5/14 : ℚ), (-1/7 : ℚ), (19/26 : ℚ)]
            pairUpper := ![(11/128 : ℚ), (1/8 : ℚ), (115/128 : ℚ)]
            anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(264770481831/1000000000000 : ℚ),(2647704818311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67638920589/10000000000000 : ℚ),(6763892059/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(802144891701/2000000000000 : ℚ),(2005362229253/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322299928727/10000000000000 : ℚ),(40287491091/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(370761217573/10000000000000 : ℚ),(185380608787/5000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(3665192671619/10000000000000 : ℚ),(183259633581/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3884943343/10000000000000 : ℚ),(242808959/625000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(1419682346271/2000000000000 : ℚ),(1774602932839/2500000000000 : ℚ)⟩] }
        )
        (.split 2 (-13/16 : ℚ)
          (.cell
            { offset := ![(-106797254831733/80000000000000 : ℚ), (-98769108354207/80000000000000 : ℚ), (-7/4 : ℚ), (-594760681653/16000000000000 : ℚ)]
              slope := ![(-185185387688499/80000000000000 : ℚ), (176201336158001/80000000000000 : ℚ), (11/4 : ℚ), (18962847287241/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(71094529513/10000000000000 : ℚ), (1733148448379/2430000000000000 : ℚ), (-2514886141633/1750000000000 : ℚ)]
              pairSlope := ![(-18734542451/312500000000 : ℚ), (-856661001833/30375000000000 : ℚ), (4264886141633/1750000000000 : ℚ)]
              pairLower := ![(-1/4 : ℚ), (-1/7 : ℚ), (45/52 : ℚ)]
              pairUpper := ![(3/32 : ℚ), (5/208 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(7054936311013/10000000000000 : ℚ),(3527468155507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5310363229/250000000000 : ℚ),(212414529161/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1601830328709/2000000000000 : ℚ),(4004575821773/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172389520793/2000000000000 : ℚ),(430973801983/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(6719318352589/10000000000000 : ℚ),(671931835259/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-80276115253441/50000000000000 : ℚ), (-4581142081599/3125000000000 : ℚ), (-11/5 : ℚ), (-248813195329/10000000000000 : ℚ)]
              slope := ![(-16105552903509/6250000000000 : ℚ), (3025899289051/1250000000000 : ℚ), (16/5 : ℚ), (917861959453/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(396304096853/110000000000000 : ℚ), (88143426287/303750000000000 : ℚ), (-7662782085017/4375000000000 : ℚ)]
              pairSlope := ![(-113283103437/3437500000000 : ℚ), (-1791746119709/151875000000000 : ℚ), (12037782085017/4375000000000 : ℚ)]
              pairLower := ![(-1/4 : ℚ), (-1/7 : ℚ), (45/52 : ℚ)]
              pairUpper := ![(3/32 : ℚ), (5/208 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩, ⟨(1332695878283/2000000000000 : ℚ),(832934923927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56548453483/5000000000000 : ℚ),(113096906967/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(4026388225877/5000000000000 : ℚ),(1610555290351/2000000000000 : ℚ)⟩, ⟨(7564748222627/10000000000000 : ℚ),(1891187055657/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229465489863/5000000000000 : ℚ),(458930979727/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(6296067050763/10000000000000 : ℚ),(1574016762691/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(4118901/625000000000 : ℚ),(65902417/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-102424816175651/80000000000000 : ℚ), (-7/4 : ℚ), (-6128669128509/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (180324027727789/80000000000000 : ℚ), (11/4 : ℚ), (30043881650893/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(658578428941/102500000000000 : ℚ), (36515128841/45000000000000 : ℚ), (-23241477384529/15859375000000 : ℚ)]
              pairSlope := ![(12273382773/640625000000 : ℚ), (222597388307/11250000000000 : ℚ), (39100852384529/15859375000000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (-1/28 : ℚ), (1461/1664 : ℚ)]
              pairUpper := ![(3/16 : ℚ), (1/8 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218881040303/5000000000000 : ℚ),(437762080607/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(8196546714899/10000000000000 : ℚ),(81965467149/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1365630984131/10000000000000 : ℚ),(341407746033/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩, ⟨(3496121062133/5000000000000 : ℚ),(6992242124267/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-76464640365121/50000000000000 : ℚ), (-11/5 : ℚ), (-2885944501921/50000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (15575848763451/6250000000000 : ℚ), (16/5 : ℚ), (1636893814281/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(588623223129/205000000000000 : ℚ), (1522732249/5000000000000 : ℚ), (-28410508668803/15859375000000 : ℚ)]
              pairSlope := ![(3939835129/400390625000 : ℚ), (76877773/9765625000 : ℚ), (44269883668803/15859375000000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (-1/28 : ℚ), (1461/1664 : ℚ)]
              pairUpper := ![(3/16 : ℚ), (1/8 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(3475665471141/5000000000000 : ℚ),(6951330942283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131179295541/5000000000000 : ℚ),(262358591083/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(311516975269/400000000000 : ℚ),(3893962190863/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40922345357/500000000000 : ℚ),(818446907141/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(233934513/10000000000000 : ℚ),(116967257/5000000000000 : ℚ)⟩, ⟨(412164020823/625000000000 : ℚ),(6594624333169/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell010Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell010Data) spanValid reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 3 (3/4 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-3559561749279/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (21261482417901/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(4281179913047/255000000000000 : ℚ), (-2221908066233/235000000000000 : ℚ), (-97549769678319/170000000000000 : ℚ)]
        pairSlope := ![(-716621098291/15937500000000 : ℚ), (2089121426189/14687500000000 : ℚ), (28021887445769/19921875000000 : ℚ)]
        pairLower := ![(-31/112 : ℚ), (1/14 : ℚ), (15/28 : ℚ)]
        pairUpper := ![(5/28 : ℚ), (9/32 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254254410661/10000000000000 : ℚ),(127127205331/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193286203799/2000000000000 : ℚ),(241607754749/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(56158616207/312500000000 : ℚ),(14376605749/80000000000 : ℚ)⟩]
        upperPowers := ![⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      { offset := ![(-14532800204161/50000000000000 : ℚ), (-35789826571/250000000000 : ℚ), (-11/5 : ℚ), (-1533575339689/50000000000000 : ℚ)]
        slope := ![(-4973792583237/6250000000000 : ℚ), (3056612377701/6250000000000 : ℚ), (16/5 : ℚ), (1059850946771/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(4530839833061/510000000000000 : ℚ), (-2626516741173/470000000000000 : ℚ), (-103284953455447/170000000000000 : ℚ)]
        pairSlope := ![(-432810720503/15937500000000 : ℚ), (1193305545621/14687500000000 : ℚ), (1105600105043/796875000000 : ℚ)]
        pairLower := ![(-31/112 : ℚ), (1/14 : ℚ), (15/28 : ℚ)]
        pairUpper := ![(5/28 : ℚ), (9/32 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(650724119471/10000000000000 : ℚ),(40670257467/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13941593997/1000000000000 : ℚ),(139415939971/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(30566123777/200000000000 : ℚ),(1528306188851/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105985094677/2000000000000 : ℚ),(264962736693/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(10250375263/625000000000 : ℚ),(164006004209/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(169627531351/1250000000000 : ℚ),(1357020250809/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(5305592054533/10000000000000 : ℚ),(2652796027267/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-8009247269797/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (35621954215749/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(11566693604357/930000000000000 : ℚ), (-2449671383623/55000000000000 : ℚ), (-6769677029323/10000000000000 : ℚ)]
        pairSlope := ![(989943422951/14531250000000 : ℚ), (2052013520851/6875000000000 : ℚ), (362141228141/234375000000 : ℚ)]
        pairLower := ![(-29/224 : ℚ), (5/28 : ℚ), (33/56 : ℚ)]
        pairUpper := ![(2/7 : ℚ), (3/8 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286044545349/5000000000000 : ℚ),(572089090699/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1619179737079/10000000000000 : ℚ),(40479493427/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(583897033841/2500000000000 : ℚ),(467117627073/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      { offset := ![(-360885428643/5000000000000 : ℚ), (-11673382150581/50000000000000 : ℚ), (-11/5 : ℚ), (-492540828979/6250000000000 : ℚ)]
        slope := ![(-1908815490337/6250000000000 : ℚ), (855658076033/1250000000000 : ℚ), (16/5 : ℚ), (2027687055119/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(2062493013023/310000000000000 : ℚ), (-3486849503869/110000000000000 : ℚ), (-27897613751619/38000000000000 : ℚ)]
        pairSlope := ![(7799259181/193750000000 : ℚ), (2751457300011/13750000000000 : ℚ), (1156499388681/742187500000 : ℚ)]
        pairLower := ![(-29/224 : ℚ), (5/28 : ℚ), (33/56 : ℚ)]
        pairUpper := ![(2/7 : ℚ), (3/8 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(530608279571/5000000000000 : ℚ),(1061216559143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358211511983/10000000000000 : ℚ),(22388219499/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(1069572595041/5000000000000 : ℚ),(2139145190083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1013843527559/10000000000000 : ℚ),(25346088189/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(7208583591/5000000000000 : ℚ),(14417167183/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(920476966693/5000000000000 : ℚ),(1840953933387/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(2903047347289/5000000000000 : ℚ),(5806094694579/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell0110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell0110Data) spanValid reserveBounds (by decide +kernel)

private def cell0111LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/2 : ℚ)
private def cell0111RightLower : Fin 4 → ℚ := Function.update cell011RightLower 0 (1/2 : ℚ)

private def cell01110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-10859135656611/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (1729447044567/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(307437375799/190000000000000 : ℚ), (-926353350031/50000000000000 : ℚ), (-3344848404043143/3154000000000000 : ℚ)]
          pairSlope := ![(19086709567/185546875000 : ℚ), (17040483299/97656250000 : ℚ), (247759573603269/123203125000000 : ℚ)]
          pairLower := ![(-1/64 : ℚ), (1/8 : ℚ), (43/56 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (9/32 : ℚ), (1503/1664 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775652546899/10000000000000 : ℚ),(7756525469/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(982640366231/5000000000000 : ℚ),(1965280732463/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(7559021163011/10000000000000 : ℚ),(1889755290753/2500000000000 : ℚ)⟩] }
        { offset := ![(-14532800204161/50000000000000 : ℚ), (-18622414141203/25000000000000 : ℚ), (-11/5 : ℚ), (-1403812478741/12500000000000 : ℚ)]
          slope := ![(-4973792583237/6250000000000 : ℚ), (1899810917119/1250000000000 : ℚ), (16/5 : ℚ), (2586805489817/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(86460431079/95000000000000 : ℚ), (-287257777167/25000000000000 : ℚ), (-19400913776778439/15770000000000000 : ℚ)]
          pairSlope := ![(172605377893/2968750000000 : ℚ), (79868081443/781250000000 : ℚ), (266296103001383/123203125000000 : ℚ)]
          pairLower := ![(-1/64 : ℚ), (1/8 : ℚ), (43/56 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (9/32 : ℚ), (1503/1664 : ℚ)]
          anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(3385893480217/10000000000000 : ℚ),(1692946740109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102095452999/2000000000000 : ℚ),(127619316249/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(4749527292797/10000000000000 : ℚ),(2374763646399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323350686227/2500000000000 : ℚ),(1293402744909/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8302217/5000000000000 : ℚ),(3320887/2000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(67099208527/156250000000 : ℚ),(4294349345729/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(7220680147941/10000000000000 : ℚ),(3610340073971/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-17193134302663/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (57921510007339/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-51325500666469/2670000000000000 : ℚ), (-926353350031/50000000000000 : ℚ), (-12015804945177/8125000000000 : ℚ)]
          pairSlope := ![(4950480006899/20859375000000 : ℚ), (17040483299/97656250000 : ℚ), (20140804945177/8125000000000 : ℚ)]
          pairLower := ![(11/128 : ℚ), (1/8 : ℚ), (99/112 : ℚ)]
          pairUpper := ![(43/112 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1228081021617/10000000000000 : ℚ),(614040510809/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164549744339/625000000000 : ℚ),(105311836377/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(222585692209/312500000000 : ℚ),(7122742150689/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14532800204161/50000000000000 : ℚ), (-79723798222131/50000000000000 : ℚ), (-11/5 : ℚ), (-1916964729191/10000000000000 : ℚ)]
          slope := ![(-4973792583237/6250000000000 : ℚ), (3205857819731/1250000000000 : ℚ), (16/5 : ℚ), (3736040810957/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-360897331439/27812500000000 : ℚ), (-287257777167/25000000000000 : ℚ), (-14708571716809/8125000000000 : ℚ)]
          pairSlope := ![(67582241839/434570312500 : ℚ), (79868081443/781250000000 : ℚ), (22833571716809/8125000000000 : ℚ)]
          pairLower := ![(11/128 : ℚ), (1/8 : ℚ), (99/112 : ℚ)]
          pairUpper := ![(43/112 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(226488063131/312500000000 : ℚ),(7247618020193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54459225261/625000000000 : ℚ),(871347604177/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(8014644549327/10000000000000 : ℚ),(500915284333/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(934010202739/5000000000000 : ℚ),(1868020405479/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3884943343/10000000000000 : ℚ),(242808959/625000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(421128823957/625000000000 : ℚ),(6738061183313/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-17431748784279/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (58431775947721/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1967438609579/87500000000000 : ℚ), (-931011720191/15500000000000 : ℚ), (-999446511502971/882500000000000 : ℚ)]
          pairSlope := ![(655327919217/2734375000000 : ℚ), (41156957153/121093750000 : ℚ), (115497052444319/55156250000000 : ℚ)]
          pairLower := ![(13/128 : ℚ), (47/208 : ℚ), (89/112 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (3/8 : ℚ), (381/416 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1245124913161/10000000000000 : ℚ),(622562456581/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(531197963161/2000000000000 : ℚ),(1327994907903/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(1062925807211/2000000000000 : ℚ),(664328629507/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(7853025793073/10000000000000 : ℚ),(3926512896537/5000000000000 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-21723754744201/25000000000000 : ℚ), (-11/5 : ℚ), (-9739788826237/50000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (10560230172349/6250000000000 : ℚ), (16/5 : ℚ), (3777463998279/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-1329020062627/87500000000000 : ℚ), (-6843402835279/155000000000000 : ℚ), (-4686002301938161/3530000000000000 : ℚ)]
          pairSlope := ![(426780618601/2734375000000 : ℚ), (4520425100867/19375000000000 : ℚ), (62702194660651/27578125000000 : ℚ)]
          pairLower := ![(13/128 : ℚ), (47/208 : ℚ), (89/112 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (3/8 : ℚ), (381/416 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(3949773589853/10000000000000 : ℚ),(1974886794927/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(442717673919/5000000000000 : ℚ),(885435347839/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(2640057543087/5000000000000 : ℚ),(211204603447/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1888731999139/10000000000000 : ℚ),(94436599957/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(2396185043467/5000000000000 : ℚ),(958474017387/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(3774255255789/5000000000000 : ℚ),(7548510511579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-24655113233769/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (72855751266463/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-327659406451087/4890000000000000 : ℚ), (-931011720191/15500000000000 : ℚ), (-5424096043801/3593750000000 : ℚ)]
          pairSlope := ![(7744942319107/19101562500000 : ℚ), (41156957153/121093750000 : ℚ), (9017846043801/3593750000000 : ℚ)]
          pairLower := ![(49/256 : ℚ), (47/208 : ℚ), (201/224 : ℚ)]
          pairUpper := ![(13/28 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220134939587/1250000000000 : ℚ),(1761079516697/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1655812528783/5000000000000 : ℚ),(3311625057567/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(7423472558913/10000000000000 : ℚ),(3711736279457/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-83077210692847/50000000000000 : ℚ), (-11/5 : ℚ), (-14579870398431/50000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (16489835966167/6250000000000 : ℚ), (16/5 : ℚ), (4984862326017/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-42088452252579/815000000000000 : ℚ), (-6843402835279/155000000000000 : ℚ), (-6660434566101/3593750000000 : ℚ)]
          pairSlope := ![(1885487164323/6367187500000 : ℚ), (4520425100867/19375000000000 : ℚ), (10254184566101/3593750000000 : ℚ)]
          pairLower := ![(49/256 : ℚ), (47/208 : ℚ), (201/224 : ℚ)]
          pairUpper := ![(13/28 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1888118424837/2500000000000 : ℚ),(7552473699349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331360690873/2500000000000 : ℚ),(1325442763493/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(8244917983083/10000000000000 : ℚ),(2061229495771/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19472118461/78125000000 : ℚ),(2492431163009/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25190081431/5000000000000 : ℚ),(50380162863/10000000000000 : ℚ)⟩, ⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(7070232981113/10000000000000 : ℚ),(3535116490557/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell01110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cell0111LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell01110Data) spanValid reserveBounds (by decide +kernel)

private def cell01111LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-7/16 : ℚ)
private def cell01111RightLower : Fin 4 → ℚ := Function.update cell0111RightLower 2 (-7/16 : ℚ)

private def cell011110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-6775632396173/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (32025144581881/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(6516672849087/1317500000000000 : ℚ), (-7541968349719/1125000000000000 : ℚ), (-16457726643751/15000000000000 : ℚ)]
        pairSlope := ![(3801627179/128662109375 : ℚ), (7293140824151/70312500000000 : ℚ), (240656099497/117187500000 : ℚ)]
        pairLower := ![(-23/224 : ℚ), (1/14 : ℚ), (25/32 : ℚ)]
        pairUpper := ![(49/256 : ℚ), (47/208 : ℚ), (233/256 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241986871291/5000000000000 : ℚ),(483973742583/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(291137678017/2000000000000 : ℚ),(727844195043/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(19123593283/10000000000000 : ℚ),(4780898321/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩] }
      { offset := ![(-14532800204161/50000000000000 : ℚ), (-18622414141203/25000000000000 : ℚ), (-11/5 : ℚ), (-3243422365741/50000000000000 : ℚ)]
        slope := ![(-4973792583237/6250000000000 : ℚ), (1899810917119/1250000000000 : ℚ), (16/5 : ℚ), (354745938131/1250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(11625159424603/5270000000000000 : ℚ), (-1640816970287/450000000000000 : ℚ), (-211142211141683/165000000000000 : ℚ)]
        pairSlope := ![(152297820451/10292968750000 : ℚ), (190045213631/3515625000000 : ℚ), (2860301782247/1289062500000 : ℚ)]
        pairLower := ![(-23/224 : ℚ), (1/14 : ℚ), (25/32 : ℚ)]
        pairUpper := ![(49/256 : ℚ), (47/208 : ℚ), (233/256 : ℚ)]
        anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(3385893480217/10000000000000 : ℚ),(1692946740109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147428289351/5000000000000 : ℚ),(294856578703/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(4749527292797/10000000000000 : ℚ),(2374763646399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(886864845327/10000000000000 : ℚ),(55429052833/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1716624969/2500000000000 : ℚ),(6866499877/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(4538664671697/10000000000000 : ℚ),(2269332335849/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(25190081431/5000000000000 : ℚ),(50380162863/10000000000000 : ℚ)⟩, ⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(924870806743/1250000000000 : ℚ),(1479793290789/2000000000000 : ℚ)⟩] }
    )
    (.split 0 (3/4 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-91422277605089/80000000000000 : ℚ), (-7/4 : ℚ), (-10995449191423/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (167744019375053/80000000000000 : ℚ), (11/4 : ℚ), (8716154328607/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3286110914343/1030000000000000 : ℚ), (-2936769648723/301250000000000 : ℚ), (-1121099881803871/802000000000000 : ℚ)]
            pairSlope := ![(23537978777/251464843750 : ℚ), (4413268282059/37656250000000 : ℚ), (299004167593/125312500000 : ℚ)]
            pairLower := ![(9/256 : ℚ), (7/72 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(121/512 : ℚ), (47/208 : ℚ), (6101/6400 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1632540671519/2500000000000 : ℚ),(6530162686077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785389227957/10000000000000 : ℚ),(392694613979/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(7624728153411/10000000000000 : ℚ),(1906182038353/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247618020699/1250000000000 : ℚ),(1980944165593/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(501738007/5000000000000 : ℚ),(200695203/2000000000000 : ℚ)⟩, ⟨(16457173391/10000000000000 : ℚ),(1028573337/625000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(18930730623/1000000000000 : ℚ),(189307306231/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(8767138961109/10000000000000 : ℚ),(876713896111/1000000000000 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-66993323385667/50000000000000 : ℚ), (-11/5 : ℚ), (-2848677906969/25000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (14222279080939/6250000000000 : ℚ), (16/5 : ℚ), (522550110171/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-876751196291/515000000000000 : ℚ), (-13155995515333/2410000000000000 : ℚ), (-1358887958434029/802000000000000 : ℚ)]
            pairSlope := ![(49344818397/1005859375000 : ℚ), (4675346308971/75312500000000 : ℚ), (838811574953/313281250000 : ℚ)]
            pairLower := ![(9/256 : ℚ), (7/72 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(121/512 : ℚ), (47/208 : ℚ), (6101/6400 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(380643882873/625000000000 : ℚ),(6090302125969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517941437629/10000000000000 : ℚ),(51794143763/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(7111139540469/10000000000000 : ℚ),(711113954047/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1306375275427/10000000000000 : ℚ),(326593818857/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(222437569/10000000000000 : ℚ),(22243757/1000000000000 : ℚ)⟩, ⟨(2882834719/5000000000000 : ℚ),(5765669439/10000000000000 : ℚ)⟩, ⟨(3451386736027/5000000000000 : ℚ),(1380554694411/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(98912074363/10000000000000 : ℚ),(24728018591/2500000000000 : ℚ)⟩, ⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(214509915549/250000000000 : ℚ),(8580396621961/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-122339259678927/80000000000000 : ℚ), (-7/4 : ℚ), (-13637997490737/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (201909072677411/80000000000000 : ℚ), (11/4 : ℚ), (9996520426101/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2568602038117/230000000000000 : ℚ), (-2936769648723/301250000000000 : ℚ), (-443027141171/273437500000 : ℚ)]
            pairSlope := ![(66631894203/449218750000 : ℚ), (4413268282059/37656250000000 : ℚ), (716464641171/273437500000 : ℚ)]
            pairLower := ![(295/3584 : ℚ), (7/72 : ℚ), (121/128 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (47/208 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(8738518548493/10000000000000 : ℚ),(4369259274247/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243535669477/2500000000000 : ℚ),(974142677909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(91776851217/100000000000 : ℚ),(9177685121701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2271936460477/10000000000000 : ℚ),(1135968230239/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2082229221/2000000000000 : ℚ),(5205573053/5000000000000 : ℚ)⟩, ⟨(16457173391/10000000000000 : ℚ),(1028573337/625000000000 : ℚ)⟩, ⟨(8567070717657/10000000000000 : ℚ),(4283535358829/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-5876620036007/3125000000000 : ℚ), (-11/5 : ℚ), (-7320101969639/50000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (17954786511873/6250000000000 : ℚ), (16/5 : ℚ), (620809062027/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-5939029513821/891250000000000 : ℚ), (-13155995515333/2410000000000000 : ℚ), (-22002961321/10937500000 : ℚ)]
            pairSlope := ![(592332324689/6962890625000 : ℚ), (4675346308971/75312500000000 : ℚ), (32940461321/10937500000 : ℚ)]
            pairLower := ![(295/3584 : ℚ), (7/72 : ℚ), (121/128 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (47/208 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(8547810961463/10000000000000 : ℚ),(1068476370183/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33273190771/500000000000 : ℚ),(665463815421/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(17533971203/19531250000 : ℚ),(8977393255937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1552022655067/10000000000000 : ℚ),(388005663767/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3384175273/10000000000000 : ℚ),(1692087637/5000000000000 : ℚ)⟩, ⟨(2882834719/5000000000000 : ℚ),(5765669439/10000000000000 : ℚ)⟩, ⟨(8352976933949/10000000000000 : ℚ),(167059538679/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-17/32 : ℚ)
        (.cell
          { offset := ![(-31023289702549/80000000000000 : ℚ), (-105222310213703/80000000000000 : ℚ), (-7/4 : ℚ), (-1656459722153/16000000000000 : ℚ)]
            slope := ![(-84325853091051/80000000000000 : ℚ), (183442826535683/80000000000000 : ℚ), (11/4 : ℚ), (7278010389551/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(180700658043/250000000000000 : ℚ), (-2794226817491/785000000000000 : ℚ), (-99194865879/66015625000 : ℚ)]
            pairSlope := ![(89001629859/1953125000000 : ℚ), (366143673357/6132812500000 : ℚ), (165210490879/66015625000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (1/14 : ℚ), (1431/1600 : ℚ)]
            pairUpper := ![(23/128 : ℚ), (43/288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩, ⟨(7515879300977/10000000000000 : ℚ),(3757939650489/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59159275791/1000000000000 : ℚ),(591592757911/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(47912416529/125000000000 : ℚ),(3832993322321/10000000000000 : ℚ)⟩, ⟨(2084577574269/2500000000000 : ℚ),(8338310297077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103380829397/625000000000 : ℚ),(1654093270353/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1471326429187/2000000000000 : ℚ),(459789509121/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(53543765689/10000000000000 : ℚ),(5354376569/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-19048565930567/50000000000000 : ℚ), (-78900229633387/50000000000000 : ℚ), (-11/5 : ℚ), (-2048537048463/25000000000000 : ℚ)]
            slope := ![(-5990703781599/6250000000000 : ℚ), (3183052699481/1250000000000 : ℚ), (16/5 : ℚ), (2082803384661/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(82698453483/250000000000000 : ℚ), (-2629387203807/1570000000000000 : ℚ), (-973769624349/528125000000 : ℚ)]
            pairSlope := ![(5142708913/244140625000 : ℚ), (649009323207/24531250000000 : ℚ), (1501894624349/528125000000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (1/14 : ℚ), (1431/1600 : ℚ)]
            pairUpper := ![(23/128 : ℚ), (43/288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(432921952967/2500000000000 : ℚ),(1731687811869/10000000000000 : ℚ)⟩, ⟨(896593518561/1250000000000 : ℚ),(7172748148489/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(372461281537/10000000000000 : ℚ),(186230640769/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2995351890799/10000000000000 : ℚ),(7488379727/25000000000 : ℚ)⟩, ⟨(3978815874351/5000000000000 : ℚ),(7957631748703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104140169233/1000000000000 : ℚ),(1041401692331/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8302217/5000000000000 : ℚ),(3320887/2000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(6996210751301/10000000000000 : ℚ),(3498105375651/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20579137869/5000000000000 : ℚ),(41158275739/10000000000000 : ℚ)⟩, ⟨(11376616051/5000000000000 : ℚ),(22753232103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-19071188786339/80000000000000 : ℚ), (-92718100486491/80000000000000 : ℚ), (-7/4 : ℚ), (-1975583664591/16000000000000 : ℚ)]
              slope := ![(-61871506477297/80000000000000 : ℚ), (169253169739841/80000000000000 : ℚ), (11/4 : ℚ), (1628297446369/3200000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-28819546694147/10410000000000000 : ℚ), (-1242096673481/110000000000000 : ℚ), (-3314905922419951/2330000000000000 : ℚ)]
              pairSlope := ![(696215397031/10166015625000 : ℚ), (200427418989/1718750000000 : ℚ), (54890137927/22753906250 : ℚ)]
              pairLower := ![(11/256 : ℚ), (1/8 : ℚ), (5763/6400 : ℚ)]
              pairUpper := ![(1349/7168 : ℚ), (29/144 : ℚ), (489/512 : ℚ)]
              anchorPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(6622721463319/10000000000000 : ℚ),(165568036583/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141113118899/2000000000000 : ℚ),(5512231207/78125000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2812341203513/10000000000000 : ℚ),(1406170601757/5000000000000 : ℚ)⟩, ⟨(1538665179453/2000000000000 : ℚ),(3846662948633/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1850338007237/10000000000000 : ℚ),(925169003619/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(936911971863/1250000000000 : ℚ),(1499059154981/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(101201831169/10000000000000 : ℚ),(10120183117/1000000000000 : ℚ)⟩, ⟨(7620398069/625000000000 : ℚ),(24385273821/2000000000000 : ℚ)⟩, ⟨(275395596411/312500000000 : ℚ),(8812659085153/10000000000000 : ℚ)⟩] }
            { offset := ![(-1081369680603/5000000000000 : ℚ), (-6809954922037/5000000000000 : ℚ), (-11/5 : ℚ), (-1257329008311/12500000000000 : ℚ)]
              slope := ![(-4059100267359/6250000000000 : ℚ), (14383321487473/6250000000000 : ℚ), (16/5 : ℚ), (479611852819/1250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-14129636935907/10410000000000000 : ℚ), (-346682280899/55000000000000 : ℚ), (-4029317721980969/2330000000000000 : ℚ)]
              pairSlope := ![(66226022009/2033203125000 : ℚ), (41755428783/687500000000 : ℚ), (1482364202057/546093750000 : ℚ)]
              pairLower := ![(11/256 : ℚ), (1/8 : ℚ), (5763/6400 : ℚ)]
              pairUpper := ![(1349/7168 : ℚ), (29/144 : ℚ), (489/512 : ℚ)]
              anchorPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(6190868110941/10000000000000 : ℚ),(3095434055471/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18288421939/400000000000 : ℚ),(114302637119/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2029550133679/10000000000000 : ℚ),(25369376671/125000000000 : ℚ)⟩, ⟨(898957592967/1250000000000 : ℚ),(7191660743737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1199029632047/10000000000000 : ℚ),(74939352003/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(52844369/1250000000000 : ℚ),(422754953/10000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(55858554933/78125000000 : ℚ),(285995801257/400000000000 : ℚ)⟩]
              upperPowers := ![⟨(47727056387/10000000000000 : ℚ),(11931764097/2500000000000 : ℚ)⟩, ⟨(59280740311/10000000000000 : ℚ),(7410092539/1250000000000 : ℚ)⟩, ⟨(8632259233481/10000000000000 : ℚ),(4316129616741/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19071188786339/80000000000000 : ℚ), (-122857545877119/80000000000000 : ℚ), (-7/4 : ℚ), (-12083226949889/80000000000000 : ℚ)]
              slope := ![(-61871506477297/80000000000000 : ℚ), (202452987602899/80000000000000 : ℚ), (11/4 : ℚ), (46277160788661/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1367487660657/163437500000000 : ℚ), (-1242096673481/110000000000000 : ℚ), (-406024297083/248828125000 : ℚ)]
              pairSlope := ![(71968945601/638427734375 : ℚ), (200427418989/1718750000000 : ℚ), (654852422083/248828125000 : ℚ)]
              pairLower := ![(43/512 : ℚ), (1/8 : ℚ), (12163/12800 : ℚ)]
              pairUpper := ![(103/448 : ℚ), (29/144 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(8775538991221/10000000000000 : ℚ),(4387769495611/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215771909819/2500000000000 : ℚ),(863087639277/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2812341203513/10000000000000 : ℚ),(1406170601757/5000000000000 : ℚ)⟩, ⟨(2300602131851/2500000000000 : ℚ),(1840481705481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84140292343/400000000000 : ℚ),(65734603393/312500000000 : ℚ)⟩]
              lowerPowers := ![⟨(11003880367/10000000000000 : ℚ),(687742523/625000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(8690295155833/10000000000000 : ℚ),(4345147577917/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(7620398069/625000000000 : ℚ),(24385273821/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1081369680603/5000000000000 : ℚ), (-18897920252371/10000000000000 : ℚ), (-11/5 : ℚ), (-6358394566059/50000000000000 : ℚ)]
              slope := ![(-4059100267359/6250000000000 : ℚ), (18015612659709/6250000000000 : ℚ), (16/5 : ℚ), (2817564801247/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-971509751719/209200000000000 : ℚ), (-346682280899/55000000000000 : ℚ), (-201879565851/99531250000 : ℚ)]
              pairSlope := ![(76091455601/1276855468750 : ℚ), (41755428783/687500000000 : ℚ), (301410815851/99531250000 : ℚ)]
              pairLower := ![(43/512 : ℚ), (1/8 : ℚ), (12163/12800 : ℚ)]
              pairUpper := ![(103/448 : ℚ), (29/144 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(2147490937769/2500000000000 : ℚ),(8589963751077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14450896741/250000000000 : ℚ),(578035869641/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2029550133679/10000000000000 : ℚ),(25369376671/125000000000 : ℚ)⟩, ⟨(4503903164927/5000000000000 : ℚ),(1801561265971/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1408782400623/10000000000000 : ℚ),(88048900039/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1804700701/5000000000000 : ℚ),(3609401403/10000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(1061618240093/1250000000000 : ℚ),(1698589184149/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(59280740311/10000000000000 : ℚ),(7410092539/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell011110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0111RightLower) (realVector cell01111LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell011110Data) spanValid reserveBounds (by decide +kernel)

private def cell011111Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-12401713696719/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (9409939413589/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-769883277407/244000000000000 : ℚ), (-19611873223309/540000000000000 : ℚ), (-1119371273973659/960000000000000 : ℚ)]
        pairSlope := ![(2478660848993/19062500000000 : ℚ), (34078859539907/135000000000000 : ℚ), (31982095761889/15000000000000 : ℚ)]
        pairLower := ![(11/448 : ℚ), (5/28 : ℚ), (671/832 : ℚ)]
        pairUpper := ![(19/64 : ℚ), (17/52 : ℚ), (59/64 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885836692621/10000000000000 : ℚ),(442918346311/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2138622593997/10000000000000 : ℚ),(1069311296999/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(93487889/2500000000000 : ℚ),(373951557/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(691923046331/1250000000000 : ℚ),(5535384370649/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      { offset := ![(-360885428643/5000000000000 : ℚ), (-21723754744201/25000000000000 : ℚ), (-11/5 : ℚ), (-6553829399059/50000000000000 : ℚ)]
        slope := ![(-1908815490337/6250000000000 : ℚ), (10560230172349/6250000000000 : ℚ), (16/5 : ℚ), (2876821580967/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(-281015303451/152500000000000 : ℚ), (-278329726487/11250000000000 : ℚ), (-439387814372827/320000000000000 : ℚ)]
        pairSlope := ![(359024742083/4765625000000 : ℚ), (3625649995877/22500000000000 : ℚ), (11627946111873/5000000000000 : ℚ)]
        pairLower := ![(11/448 : ℚ), (5/28 : ℚ), (671/832 : ℚ)]
        pairUpper := ![(19/64 : ℚ), (17/52 : ℚ), (59/64 : ℚ)]
        anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(3949773589853/10000000000000 : ℚ),(1974886794927/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232735419/3906250000 : ℚ),(595802672641/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(2640057543087/5000000000000 : ℚ),(211204603447/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1438410790483/10000000000000 : ℚ),(359602697621/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(70528873/10000000000000 : ℚ),(35264437/5000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(5024784264951/10000000000000 : ℚ),(628098033119/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(205227524349/10000000000000 : ℚ),(4104550487/200000000000 : ℚ)⟩, ⟨(34924955529/1250000000000 : ℚ),(279399644233/10000000000000 : ℚ)⟩, ⟨(3854078222307/5000000000000 : ℚ),(1541631288923/2000000000000 : ℚ)⟩] }
    )
    (.split 0 (3/4 : ℚ)
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-19089698551039/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (61909713444601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3398866422659/97500000000000 : ℚ), (-99588498181567/2350000000000000 : ℚ), (-4788649970211/3144531250000 : ℚ)]
          pairSlope := ![(623078009309/2285156250000 : ℚ), (19899495763641/73437500000000 : ℚ), (7933181220211/3144531250000 : ℚ)]
          pairLower := ![(75/512 : ℚ), (29/144 : ℚ), (1503/1664 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (17/52 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1363549896501/10000000000000 : ℚ),(681774948251/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562815576769/2000000000000 : ℚ),(1407038941923/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1016145919/200000000000 : ℚ),(50807295951/10000000000000 : ℚ)⟩, ⟨(7620398069/625000000000 : ℚ),(24385273821/2000000000000 : ℚ)⟩, ⟨(7559021163011/10000000000000 : ℚ),(1889755290753/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-83077210692847/50000000000000 : ℚ), (-11/5 : ℚ), (-10825910557591/50000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (16489835966167/6250000000000 : ℚ), (16/5 : ℚ), (4062251647271/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-2366326187803/97500000000000 : ℚ), (-69053852804897/2350000000000000 : ℚ), (-11776516538377/6289062500000 : ℚ)]
          pairSlope := ![(412005292207/2285156250000 : ℚ), (25753911758757/146875000000000 : ℚ), (18065579038377/6289062500000 : ℚ)]
          pairLower := ![(75/512 : ℚ), (29/144 : ℚ), (1503/1664 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (17/52 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1888118424837/2500000000000 : ℚ),(7552473699349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(246043421763/2500000000000 : ℚ),(984173687053/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(8244917983083/10000000000000 : ℚ),(2061229495771/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(406225164727/2000000000000 : ℚ),(507781455909/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5351458679/2500000000000 : ℚ),(21405834717/10000000000000 : ℚ)⟩, ⟨(59280740311/10000000000000 : ℚ),(7410092539/1250000000000 : ℚ)⟩, ⟨(7220680147941/10000000000000 : ℚ),(3610340073971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(34924955529/1250000000000 : ℚ),(279399644233/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-10555240450479/80000000000000 : ℚ), (-95344675582629/80000000000000 : ℚ), (-7/4 : ℚ), (-2583493129299/16000000000000 : ℚ)]
              slope := ![(-8492444888147/16000000000000 : ℚ), (172288830634877/80000000000000 : ℚ), (11/4 : ℚ), (1931424198143/3200000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-227192197369333/20010000000000000 : ℚ), (-18931748937513/755000000000000 : ℚ), (-6330246392528051/4390000000000000 : ℚ)]
              pairSlope := ![(635397901061/4885253906250 : ℚ), (22352073093/117968750000 : ℚ), (250317470717/102890625000 : ℚ)]
              pairLower := ![(13/128 : ℚ), (5/28 : ℚ), (2901/3200 : ℚ)]
              pairUpper := ![(3457/14336 : ℚ), (73/288 : ℚ), (981/1024 : ℚ)]
              anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(3405166985093/5000000000000 : ℚ),(6810333970187/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184535223521/2000000000000 : ℚ),(461338058803/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(7831310483403/10000000000000 : ℚ),(1957827620851/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1097400112581/5000000000000 : ℚ),(2194800225163/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(763561133213/1000000000000 : ℚ),(7635611332131/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(6253113859/312500000000 : ℚ),(200099643489/10000000000000 : ℚ)⟩, ⟨(229513652273/10000000000000 : ℚ),(114756826137/5000000000000 : ℚ)⟩, ⟨(1777439737143/2000000000000 : ℚ),(2221799671429/2500000000000 : ℚ)⟩] }
            { offset := ![(-1358203373507/12500000000000 : ℚ), (-70349559121377/50000000000000 : ℚ), (-11/5 : ℚ), (-6872051290827/50000000000000 : ℚ)]
              slope := ![(-2528727735397/6250000000000 : ℚ), (14708375997199/6250000000000 : ℚ), (16/5 : ℚ), (2972141072261/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-130691984703901/20010000000000000 : ℚ), (-23936578082639/1510000000000000 : ℚ), (-7711267177204481/4390000000000000 : ℚ)]
              pairSlope := ![(692113614703/9770507812500 : ℚ), (5255038885887/47187500000000 : ℚ), (352848709561/128613281250 : ℚ)]
              pairLower := ![(13/128 : ℚ), (5/28 : ℚ), (2901/3200 : ℚ)]
              pairUpper := ![(3457/14336 : ℚ), (73/288 : ℚ), (981/1024 : ℚ)]
              anchorPowers := ![⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩, ⟨(3197707232789/5000000000000 : ℚ),(6395414465579/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78091491941/1250000000000 : ℚ),(624731935529/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(632181933849/5000000000000 : ℚ),(1264363867699/10000000000000 : ℚ)⟩, ⟨(7354187998599/10000000000000 : ℚ),(36770939993/50000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148607053613/1000000000000 : ℚ),(1486070536131/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(913235561347/1250000000000 : ℚ),(7305884490777/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(105503881851/10000000000000 : ℚ),(26375970463/2500000000000 : ℚ)⟩, ⟨(123759113999/10000000000000 : ℚ),(61879557/5000000000 : ℚ)⟩, ⟨(435863966451/500000000000 : ℚ),(8717279329021/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-10555240450479/80000000000000 : ℚ), (-24779661046201/16000000000000 : ℚ), (-7/4 : ℚ), (-3068873384337/16000000000000 : ℚ)]
              slope := ![(-8492444888147/16000000000000 : ℚ), (203542698187389/80000000000000 : ℚ), (11/4 : ℚ), (53876533182879/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-53084113659/2500000000000 : ℚ), (-18931748937513/755000000000000 : ℚ), (-5889796453/3593750000 : ℚ)]
              pairSlope := ![(900391607941/4902343750000 : ℚ), (22352073093/117968750000 : ℚ), (9483546453/3593750000 : ℚ)]
              pairLower := ![(251/1792 : ℚ), (5/28 : ℚ), (6101/6400 : ℚ)]
              pairUpper := ![(251/896 : ℚ), (73/288 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(884987894507/1000000000000 : ℚ),(8849878945071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109602620869/1000000000000 : ℚ),(1096026208691/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(9251940826699/10000000000000 : ℚ),(92519408267/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1224466663247/5000000000000 : ℚ),(489786665299/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(44918290489/10000000000000 : ℚ),(4491829049/1000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(8767138961109/10000000000000 : ℚ),(876713896111/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(60434607123/2000000000000 : ℚ),(9442907363/312500000000 : ℚ)⟩, ⟨(229513652273/10000000000000 : ℚ),(114756826137/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1358203373507/12500000000000 : ℚ), (-3816866975569/2000000000000 : ℚ), (-11/5 : ℚ), (-8396405695543/50000000000000 : ℚ)]
              slope := ![(-2528727735397/6250000000000 : ℚ), (18137601665887/6250000000000 : ℚ), (16/5 : ℚ), (3411039488507/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-133345457401/10000000000000 : ℚ), (-23936578082639/1510000000000000 : ℚ), (-952415878039/467187500000 : ℚ)]
              pairSlope := ![(265811846769/2451171875000 : ℚ), (5255038885887/47187500000000 : ℚ), (1419603378039/467187500000 : ℚ)]
              pairLower := ![(251/1792 : ℚ), (5/28 : ℚ), (6101/6400 : ℚ)]
              pairUpper := ![(251/896 : ℚ), (73/288 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩, ⟨(4337348835873/5000000000000 : ℚ),(8674697671747/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190827402171/2500000000000 : ℚ),(152661921737/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(632181933849/5000000000000 : ℚ),(1264363867699/10000000000000 : ℚ)⟩, ⟨(9068800832943/10000000000000 : ℚ),(566800052059/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1705519744253/10000000000000 : ℚ),(852759872127/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(9273513233/5000000000000 : ℚ),(18547026467/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(214509915549/250000000000 : ℚ),(8580396621961/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(85219755167/5000000000000 : ℚ),(34087902067/2000000000000 : ℚ)⟩, ⟨(123759113999/10000000000000 : ℚ),(61879557/5000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-992511403959/16000000000000 : ℚ), (-98018119460587/80000000000000 : ℚ), (-7/4 : ℚ), (-16494010483437/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (1402780716403/640000000000 : ℚ), (11/4 : ℚ), (11282283411861/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-64902555530387/2400000000000000 : ℚ), (-685524710271/14800000000000 : ℚ), (-23519210283273/16093750000000 : ℚ)]
              pairSlope := ![(1963111229947/9375000000000 : ℚ), (12818953919079/46250000000000 : ℚ), (394850357679/160937500000 : ℚ)]
              pairLower := ![(41/256 : ℚ), (13/56 : ℚ), (5841/6400 : ℚ)]
              pairUpper := ![(527/1792 : ℚ), (11/36 : ℚ), (123/128 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(7001294247183/10000000000000 : ℚ),(437580890449/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(589071802979/5000000000000 : ℚ),(1178143605959/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(3985172489781/5000000000000 : ℚ),(7970344979563/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2564155320877/10000000000000 : ℚ),(1282077660439/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(972198399361/1250000000000 : ℚ),(7777587194889/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(172690990913/5000000000000 : ℚ),(345381981827/10000000000000 : ℚ)⟩, ⟨(38370548471/1000000000000 : ℚ),(383705484711/10000000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩] }
            { offset := ![(-1128751383929/25000000000000 : ℚ), (-36325078778399/25000000000000 : ℚ), (-11/5 : ℚ), (-9132825751277/50000000000000 : ℚ)]
              slope := ![(-1382585427197/6250000000000 : ℚ), (15037396803911/6250000000000 : ℚ), (16/5 : ℚ), (722800718823/1250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-42138130669667/2400000000000000 : ℚ), (-11945506388537/370000000000000 : ℚ), (-918794401373531/515000000000000 : ℚ)]
              pairSlope := ![(1194471659227/9375000000000 : ℚ), (8293311790407/46250000000000 : ℚ), (1338675491789/482812500000 : ℚ)]
              pairLower := ![(41/256 : ℚ), (13/56 : ℚ), (5841/6400 : ℚ)]
              pairUpper := ![(527/1792 : ℚ), (11/36 : ℚ), (123/128 : ℚ)]
              anchorPowers := ![⟨(205227524349/10000000000000 : ℚ),(4104550487/200000000000 : ℚ)⟩, ⟨(6604559777889/10000000000000 : ℚ),(660455977789/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(415128443239/5000000000000 : ℚ),(830256886479/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345646356799/5000000000000 : ℚ),(691292713599/10000000000000 : ℚ)⟩, ⟨(1503739680391/2000000000000 : ℚ),(1879674600489/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1807001797057/10000000000000 : ℚ),(903500898529/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1424001533/500000000000 : ℚ),(28480030661/10000000000000 : ℚ)⟩, ⟨(93415090947/10000000000000 : ℚ),(23353772737/2500000000000 : ℚ)⟩, ⟨(3732098930903/5000000000000 : ℚ),(7464197861807/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(199118839121/10000000000000 : ℚ),(99559419561/5000000000000 : ℚ)⟩, ⟨(56263740159/2500000000000 : ℚ),(225054960637/10000000000000 : ℚ)⟩, ⟨(1760574670719/2000000000000 : ℚ),(2200718338399/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-992511403959/16000000000000 : ℚ), (-124944657904987/80000000000000 : ℚ), (-7/4 : ℚ), (-19116822754677/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (204634914815199/80000000000000 : ℚ), (11/4 : ℚ), (61965677597681/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-5406819662547/130000000000000 : ℚ), (-685524710271/14800000000000 : ℚ), (-718867465287/436718750000 : ℚ)]
              pairSlope := ![(126755755833/469726562500 : ℚ), (12818953919079/46250000000000 : ℚ), (1155586215287/436718750000 : ℚ)]
              pairLower := ![(703/3584 : ℚ), (13/56 : ℚ), (12241/12800 : ℚ)]
              pairUpper := ![(37/112 : ℚ), (11/36 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(8924618421783/10000000000000 : ℚ),(1115577302723/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(682743669809/5000000000000 : ℚ),(1365487339619/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(4650793518527/5000000000000 : ℚ),(1860317407411/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(563324341797/2000000000000 : ℚ),(1408310854493/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(5670027241/500000000000 : ℚ),(113400544821/10000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(1105551723089/1250000000000 : ℚ),(8844413784713/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(38370548471/1000000000000 : ℚ),(383705484711/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1128751383929/25000000000000 : ℚ), (-48180024576941/25000000000000 : ℚ), (-11/5 : ℚ), (-10843812085939/50000000000000 : ℚ)]
              slope := ![(-1382585427197/6250000000000 : ℚ), (18260039848913/6250000000000 : ℚ), (16/5 : ℚ), (4066868574813/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-117049183187/4062500000000 : ℚ), (-11945506388537/370000000000000 : ℚ), (-223704209641/109179687500 : ℚ)]
              pairSlope := ![(164090422979/939453125000 : ℚ), (8293311790407/46250000000000 : ℚ), (332883897141/109179687500 : ℚ)]
              pairLower := ![(703/3584 : ℚ), (13/56 : ℚ), (12241/12800 : ℚ)]
              pairUpper := ![(37/112 : ℚ), (11/36 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(205227524349/10000000000000 : ℚ),(4104550487/200000000000 : ℚ)⟩, ⟨(8760004468533/10000000000000 : ℚ),(4380002234267/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6161256867/62500000000 : ℚ),(985801098721/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345646356799/5000000000000 : ℚ),(691292713599/10000000000000 : ℚ)⟩, ⟨(1141252490557/1250000000000 : ℚ),(9130019924457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1016717143703/5000000000000 : ℚ),(2033434287407/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(54485311341/10000000000000 : ℚ),(27242655671/5000000000000 : ℚ)⟩, ⟨(93415090947/10000000000000 : ℚ),(23353772737/2500000000000 : ℚ)⟩, ⟨(1733692882287/2000000000000 : ℚ),(2167116102859/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(288900201311/10000000000000 : ℚ),(9028131291/312500000000 : ℚ)⟩, ⟨(56263740159/2500000000000 : ℚ),(225054960637/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell011111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell01111RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell011111Data) spanValid reserveBounds (by decide +kernel)

private theorem cell01111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0111RightLower) (realVector cellLeftUpper) :=
  covered_range_split 2 cell011110Proof cell011111Proof

private theorem cell0111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  covered_range_split 0 cell01110Proof cell01111Proof

private theorem cell011Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_range_split 3 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_range_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_range_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/2 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.cell
      { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-4732599854791/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (25486711017471/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(2312909532599/110000000000000 : ℚ), (-46168459776463/410000000000000 : ℚ), (-147556583784549/670000000000000 : ℚ)]
        pairSlope := ![(-29442506933/6875000000000 : ℚ), (648026402261/1281250000000 : ℚ), (9238396349077/10468750000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (2/7 : ℚ), (2/7 : ℚ)]
        pairUpper := ![(27/112 : ℚ), (15/32 : ℚ), (47/64 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338042846769/10000000000000 : ℚ),(33804284677/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115848686443/1000000000000 : ℚ),(1158486864431/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
      { offset := ![(-289478803193/50000000000000 : ℚ), (-86045336051/25000000000000 : ℚ), (-11/5 : ℚ), (-106812167051/2500000000000 : ℚ)]
        slope := ![(-336848061881/6250000000000 : ℚ), (9423574771/250000000000 : ℚ), (16/5 : ℚ), (266217984811/1250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(6148589699749/550000000000000 : ℚ), (-7517368278827/82000000000000 : ℚ), (-83372893768459/402000000000000 : ℚ)]
        pairSlope := ![(-91063730499/34375000000000 : ℚ), (2462586411747/6406250000000 : ℚ), (24792842972107/31406250000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (2/7 : ℚ), (2/7 : ℚ)]
        pairUpper := ![(27/112 : ℚ), (15/32 : ℚ), (47/64 : ℚ)]
        anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194203940091/10000000000000 : ℚ),(48550985023/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(117794684637/10000000000000 : ℚ),(58897342319/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(665544962027/10000000000000 : ℚ),(166386240507/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(105406252401/10000000000000 : ℚ),(52703126201/5000000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(3723378859933/10000000000000 : ℚ),(1861689429967/5000000000000 : ℚ)⟩] }
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-8709684881111/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (37574067598881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1924016953/400000000000 : ℚ), (-4217650496023/19000000000000 : ℚ), (-179538148903573/625000000000000 : ℚ)]
          pairSlope := ![(10804402831/156250000000 : ℚ), (2256215656793/2968750000000 : ℚ), (9044475211961/9765625000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/28 : ℚ), (11/28 : ℚ)]
          pairUpper := ![(1/4 : ℚ), (9/16 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(622120348649/10000000000000 : ℚ),(12442406973/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(341582432717/2000000000000 : ℚ),(853956081793/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-133475495883/25000000000000 : ℚ), (-11/5 : ℚ), (-135753522501/1562500000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (2548790821/50000000000 : ℚ), (16/5 : ℚ), (86734027303/250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(124024235447/50000000000000 : ℚ), (-9527633463643/47500000000000 : ℚ), (-85397586682297/312500000000000 : ℚ)]
          pairSlope := ![(117013137087/3125000000000 : ℚ), (189585286387/296875000000 : ℚ), (16086591506391/19531250000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/28 : ℚ), (11/28 : ℚ)]
          pairUpper := ![(1/4 : ℚ), (9/16 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(24268271977/10000000000000 : ℚ),(12134135989/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(394919338183/10000000000000 : ℚ),(49364917273/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(19912428289/1250000000000 : ℚ),(159299426313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1084175341287/10000000000000 : ℚ),(135521917661/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(700266176091/2500000000000 : ℚ),(560212940873/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-15483452780359/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (54186793052183/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-751089092189/72500000000000 : ℚ), (-4217650496023/19000000000000 : ℚ), (-289661133532777/530000000000000 : ℚ)]
          pairSlope := ![(469729796277/2265625000000 : ℚ), (2256215656793/2968750000000 : ℚ), (22338920413719/16562500000000 : ℚ)]
          pairLower := ![(23/448 : ℚ), (11/28 : ℚ), (61/112 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (9/16 : ℚ), (25/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1105960912881/10000000000000 : ℚ),(552980456441/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1231518023913/5000000000000 : ℚ),(2463036047827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2842739149/10000000000000 : ℚ),(56854783/200000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-2804291764707/25000000000000 : ℚ), (-11/5 : ℚ), (-42425163279/250000000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (2584693759721/6250000000000 : ℚ), (16/5 : ℚ), (3435752081743/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-2460731394299/362500000000000 : ℚ), (-9527633463643/47500000000000 : ℚ), (-75834818294239/132500000000000 : ℚ)]
          pairSlope := ![(3028647457549/22656250000000 : ℚ), (189585286387/296875000000 : ℚ), (10877770015539/8281250000000 : ℚ)]
          pairLower := ![(23/448 : ℚ), (11/28 : ℚ), (61/112 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (9/16 : ℚ), (25/32 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(101974245989/2000000000000 : ℚ),(254935614973/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(771366605071/10000000000000 : ℚ),(48210412817/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(64617343993/500000000000 : ℚ),(1292346879861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1717876040871/10000000000000 : ℚ),(214734505109/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11675069/156250000000 : ℚ),(747204417/10000000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(4538664671697/10000000000000 : ℚ),(2269332335849/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell100Data) spanValid reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-14970377853211/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (10607431347953/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-381212927783/105000000000000 : ℚ), (-46168459776463/410000000000000 : ℚ), (-529065708900169/670000000000000 : ℚ)]
          pairSlope := ![(382848509423/1875000000000 : ℚ), (648026402261/1281250000000 : ℚ), (8845441270771/5234375000000 : ℚ)]
          pairLower := ![(1/56 : ℚ), (2/7 : ℚ), (9/14 : ℚ)]
          pairUpper := ![(11/28 : ℚ), (15/32 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1069312703799/10000000000000 : ℚ),(5346563519/50000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2410779851807/10000000000000 : ℚ),(75336870369/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
        { offset := ![(-289478803193/50000000000000 : ℚ), (-8920155138459/25000000000000 : ℚ), (-11/5 : ℚ), (-815875025991/5000000000000 : ℚ)]
          slope := ![(-336848061881/6250000000000 : ℚ), (5726795524623/6250000000000 : ℚ), (16/5 : ℚ), (3344365824483/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-62802520117/26250000000000 : ℚ), (-7517368278827/82000000000000 : ℚ), (-587030341516329/670000000000000 : ℚ)]
          pairSlope := ![(251477373487/1875000000000 : ℚ), (2462586411747/6406250000000 : ℚ), (911428402969/523437500000 : ℚ)]
          pairLower := ![(1/56 : ℚ), (2/7 : ℚ), (9/14 : ℚ)]
          pairUpper := ![(11/28 : ℚ), (15/32 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1621846388809/10000000000000 : ℚ),(162184638881/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(741704569081/10000000000000 : ℚ),(370852284541/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(2863397762311/10000000000000 : ℚ),(357924720289/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1672182912241/10000000000000 : ℚ),(836091456121/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25456477/10000000000000 : ℚ),(12728239/5000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(608003843543/2500000000000 : ℚ),(2432015374173/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(3169068550591/5000000000000 : ℚ),(6338137101183/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-24911198948297/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (73336402946367/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7847213485707/125000000000000 : ℚ), (-4217650496023/19000000000000 : ℚ), (-9121725971231/10000000000000 : ℚ)]
          pairSlope := ![(825892958051/1953125000000 : ℚ), (2256215656793/2968750000000 : ℚ), (107854237463/58593750000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (11/28 : ℚ), (39/56 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (9/16 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222421419181/1250000000000 : ℚ),(1779371353449/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1666736430599/5000000000000 : ℚ),(3333472861199/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(115547516833/312500000000 : ℚ),(3697520538657/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-5188658954947/10000000000000 : ℚ), (-11/5 : ℚ), (-73781186637/250000000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (7408235875437/6250000000000 : ℚ), (16/5 : ℚ), (5026240569219/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-36741932290589/750000000000000 : ℚ), (-9527633463643/47500000000000 : ℚ), (-3750044040503/3625000000000 : ℚ)]
          pairSlope := ![(7397252974979/23437500000000 : ℚ), (189585286387/296875000000 : ℚ), (5265094251893/2718750000000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (11/28 : ℚ), (39/56 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (9/16 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(589620335789/2500000000000 : ℚ),(2358481343157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1341476120671/10000000000000 : ℚ),(41921128771/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1852058968859/5000000000000 : ℚ),(3704117937719/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2513120284609/10000000000000 : ℚ),(251312028461/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31437779123/10000000000000 : ℚ),(7859444781/2500000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(3141991863559/10000000000000 : ℚ),(78549796589/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(3451386736027/5000000000000 : ℚ),(1380554694411/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 0 (1/2 : ℚ)
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-29841785990951/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (16453553802191/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-73478620274511/730000000000000 : ℚ), (-79181195150407/590000000000000 : ℚ), (-523327860989/390625000000 : ℚ)]
            pairSlope := ![(6046563106339/11406250000000 : ℚ), (2543708753807/4609375000000 : ℚ), (913952860989/390625000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (17/52 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(61/112 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2131556142209/10000000000000 : ℚ),(213155614221/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29214406609/78125000000 : ℚ),(3739444045953/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1164385955667/2000000000000 : ℚ),(181935305573/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-66749184426141/50000000000000 : ℚ), (-11/5 : ℚ), (-18207060801003/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (14186626162797/6250000000000 : ℚ), (16/5 : ℚ), (5807475901447/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1213653848497/14600000000000 : ℚ), (-13179229144793/118000000000000 : ℚ), (-20198919261141/12500000000000 : ℚ)]
            pairSlope := ![(9474443212647/22812500000000 : ℚ), (3937314049773/9218750000000 : ℚ), (32698919261141/12500000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (17/52 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(61/112 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(3034053837551/5000000000000 : ℚ),(6068107675103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206898418193/1250000000000 : ℚ),(331037469109/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(3546656540699/5000000000000 : ℚ),(7093313081399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2903737950723/10000000000000 : ℚ),(725934487681/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(34924955529/1250000000000 : ℚ),(279399644233/10000000000000 : ℚ)⟩, ⟨(1332181454959/2500000000000 : ℚ),(5328725819837/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-20350527038923/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (64481451656479/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-91022454027243/2245000000000000 : ℚ), (-204194045234777/2070000000000000 : ℚ), (-838897989563227/678000000000000 : ℚ)]
              pairSlope := ![(2666180497841/8769531250000 : ℚ), (59112904373341/129375000000000 : ℚ), (14646003060221/6621093750000 : ℚ)]
              pairLower := ![(17/112 : ℚ), (2/7 : ℚ), (173/208 : ℚ)]
              pairUpper := ![(103/256 : ℚ), (89/208 : ℚ), (239/256 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1453609074207/10000000000000 : ℚ),(45425283569/312500000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1465487537647/5000000000000 : ℚ),(586195015059/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(3012469210321/5000000000000 : ℚ),(6024938420643/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
            { offset := ![(-289478803193/50000000000000 : ℚ), (-10065162667027/10000000000000 : ℚ), (-11/5 : ℚ), (-2915588941333/12500000000000 : ℚ)]
              slope := ![(-336848061881/6250000000000 : ℚ), (11682981830689/6250000000000 : ℚ), (16/5 : ℚ), (4275511668153/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-13037272063807/449000000000000 : ℚ), (-32380357063837/414000000000000 : ℚ), (-4986254049257083/3390000000000000 : ℚ)]
              pairSlope := ![(454041246533/2192382812500 : ℚ), (43636561564141/129375000000000 : ℚ), (1612365509209/662109375000 : ℚ)]
              pairLower := ![(17/112 : ℚ), (2/7 : ℚ), (173/208 : ℚ)]
              pairUpper := ![(103/256 : ℚ), (89/208 : ℚ), (239/256 : ℚ)]
              anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1143768484889/2500000000000 : ℚ),(4575073939557/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1060214160483/10000000000000 : ℚ),(265053540121/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(365093182209/625000000000 : ℚ),(1168298183069/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534438958519/2500000000000 : ℚ),(2137755834077/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(959398129/400000000000 : ℚ),(11992476613/5000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(2772776486211/5000000000000 : ℚ),(5545552972423/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(542889234977/10000000000000 : ℚ),(271444617489/5000000000000 : ℚ)⟩, ⟨(661066804183/10000000000000 : ℚ),(82633350523/1250000000000 : ℚ)⟩, ⟨(4013057647141/5000000000000 : ℚ),(8026115294283/10000000000000 : ℚ)⟩] }
          )
          (.split 0 (3/4 : ℚ)
            (.cell
              { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-27931372560109/80000000000000 : ℚ)]
                slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (78876091160031/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-8882774347837/90000000000000 : ℚ), (-49339211930661/458000000000000 : ℚ), (-8486582345019/5468750000000 : ℚ)]
                pairSlope := ![(40171378211/84375000000 : ℚ), (68433671383389/143125000000000 : ℚ), (13955332345019/5468750000000 : ℚ)]
                pairLower := ![(33/128 : ℚ), (11/36 : ℚ), (381/416 : ℚ)]
                pairUpper := ![(15/32 : ℚ), (89/208 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(997549020003/5000000000000 : ℚ),(1995098040007/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358527687091/1000000000000 : ℚ),(3585276870911/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(38370548471/1000000000000 : ℚ),(383705484711/10000000000000 : ℚ)⟩, ⟨(7853025793073/10000000000000 : ℚ),(3926512896537/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-289478803193/50000000000000 : ℚ), (-17305269078499/10000000000000 : ℚ), (-11/5 : ℚ), (-16857983377419/50000000000000 : ℚ)]
                slope := ![(-336848061881/6250000000000 : ℚ), (3391501538063/1250000000000 : ℚ), (16/5 : ℚ), (5508094583573/6250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-6331699657/80000000000 : ℚ), (-197861188523011/2290000000000000 : ℚ), (-20931863349473/10937500000000 : ℚ)]
                pairSlope := ![(1397168937/3906250000 : ℚ), (51013385694999/143125000000000 : ℚ), (31869363349473/10937500000000 : ℚ)]
                pairLower := ![(33/128 : ℚ), (11/36 : ℚ), (381/416 : ℚ)]
                pairUpper := ![(15/32 : ℚ), (89/208 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1966507849829/2500000000000 : ℚ),(7866031399317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7662719717/50000000000 : ℚ),(1532543943401/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(8478753845157/10000000000000 : ℚ),(4239376922579/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1377023645893/5000000000000 : ℚ),(2754047291787/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(65334520647/5000000000000 : ℚ),(26133808259/2000000000000 : ℚ)⟩, ⟨(56263740159/2500000000000 : ℚ),(225054960637/10000000000000 : ℚ)⟩, ⟨(3774255255789/5000000000000 : ℚ),(7548510511579/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(661066804183/10000000000000 : ℚ),(82633350523/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-24348176749299/80000000000000 : ℚ)]
                slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (72277258129527/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-67174795752809/950000000000000 : ℚ), (-115839440358683/1250000000000000 : ℚ), (-1266268273613/812500000000 : ℚ)]
                pairSlope := ![(5836810269381/14843750000000 : ℚ), (17031489809229/39062500000000 : ℚ), (2078768273613/812500000000 : ℚ)]
                pairLower := ![(7/32 : ℚ), (2/7 : ℚ), (147/160 : ℚ)]
                pairUpper := ![(193/448 : ℚ), (59/144 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1739155482091/10000000000000 : ℚ),(434788870523/2500000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1642664957489/5000000000000 : ℚ),(3285329914979/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(3960615863193/5000000000000 : ℚ),(7921231726387/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(986888438677/10000000000000 : ℚ),(493444219339/5000000000000 : ℚ)⟩, ⟨(429849259671/5000000000000 : ℚ),(859698519343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-289478803193/50000000000000 : ℚ), (-17305269078499/10000000000000 : ℚ), (-11/5 : ℚ), (-898054828809/3125000000000 : ℚ)]
                slope := ![(-336848061881/6250000000000 : ℚ), (3391501538063/1250000000000 : ℚ), (16/5 : ℚ), (4935154164407/6250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-51302396184719/950000000000000 : ℚ), (-90736170763747/1250000000000000 : ℚ), (-1562646097837/812500000000 : ℚ)]
                pairSlope := ![(1047143805659/3710937500000 : ℚ), (24812635196097/78125000000000 : ℚ), (2375146097837/812500000000 : ℚ)]
                pairLower := ![(7/32 : ℚ), (2/7 : ℚ), (147/160 : ℚ)]
                pairUpper := ![(193/448 : ℚ), (59/144 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1966507849829/2500000000000 : ℚ),(7866031399317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52250462767/400000000000 : ℚ),(163282696147/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(8478753845157/10000000000000 : ℚ),(4239376922579/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2467577082203/10000000000000 : ℚ),(616894270551/2500000000000 : ℚ)⟩]
                lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(3812426951081/5000000000000 : ℚ),(7624853902163/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(67560638297/1000000000000 : ℚ),(675606382971/10000000000000 : ℚ)⟩, ⟨(575395501951/10000000000000 : ℚ),(4495277359/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
        )
      )
      (.split 0 (1/2 : ℚ)
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-40987275730111/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (100678342199391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-78231409484561/370000000000000 : ℚ), (-34789183529141/140000000000000 : ℚ), (-14861843467589/10625000000000 : ℚ)]
            pairSlope := ![(561957118141/722656250000 : ℚ), (7062316424761/8750000000000 : ℚ), (25486843467589/10625000000000 : ℚ)]
            pairLower := ![(43/128 : ℚ), (89/208 : ℚ), (95/112 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2927662552149/10000000000000 : ℚ),(58553251043/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457628828179/1000000000000 : ℚ),(4576288281791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1589755590443/2500000000000 : ℚ),(6359022361773/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-18194866054873/12500000000000 : ℚ), (-11/5 : ℚ), (-26340083179759/50000000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (15055792194091/6250000000000 : ℚ), (16/5 : ℚ), (7485948065129/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-35588578574727/185000000000000 : ℚ), (-3191904097583/14000000000000 : ℚ), (-4510048482511/2656250000000 : ℚ)]
            pairSlope := ![(1917559854871/2890625000000 : ℚ), (3007088151951/4375000000000 : ℚ), (7166298482511/2656250000000 : ℚ)]
            pairLower := ![(43/128 : ℚ), (89/208 : ℚ), (95/112 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(6616314929043/10000000000000 : ℚ),(1654078732261/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119727650817/500000000000 : ℚ),(2394553016341/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1505579219409/2000000000000 : ℚ),(3763948048523/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(935743508141/2500000000000 : ℚ),(748594806513/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152404278513/5000000000000 : ℚ),(304808557027/10000000000000 : ℚ)⟩, ⟨(661066804183/10000000000000 : ℚ),(82633350523/1250000000000 : ℚ)⟩, ⟨(5904972295707/10000000000000 : ℚ),(1476243073927/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-33945638057979/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (89297663907353/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-90786817913483/635000000000000 : ℚ), (-1524185162069/7500000000000 : ℚ), (-13185361055123/9296875000000 : ℚ)]
            pairSlope := ![(2458742963047/3968750000000 : ℚ), (29380046548489/41250000000000 : ℚ), (22482236055123/9296875000000 : ℚ)]
            pairLower := ![(125/448 : ℚ), (11/28 : ℚ), (713/832 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (55/104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2424688432711/10000000000000 : ℚ),(303086054089/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4058984723061/10000000000000 : ℚ),(2029492361531/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74718476129/2500000000000 : ℚ),(298873904517/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(6541194453057/10000000000000 : ℚ),(3270597226529/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-18194866054873/12500000000000 : ℚ), (-11/5 : ℚ), (-5288055081157/12500000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (15055792194091/6250000000000 : ℚ), (16/5 : ℚ), (6438055972893/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-38971253493133/317500000000000 : ℚ), (-1015689988277/5625000000000 : ℚ), (-32076661099711/18593750000000 : ℚ)]
            pairSlope := ![(2481585072939/4960937500000 : ℚ), (290890063009/495000000000 : ℚ), (50670411099711/18593750000000 : ℚ)]
            pairLower := ![(125/448 : ℚ), (11/28 : ℚ), (713/832 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (55/104 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(6616314929043/10000000000000 : ℚ),(1654078732261/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1922929120419/10000000000000 : ℚ),(96146456021/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1505579219409/2000000000000 : ℚ),(3763948048523/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1609513993223/5000000000000 : ℚ),(3219027986447/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(168276083983/10000000000000 : ℚ),(10517255249/625000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(1525569017313/2500000000000 : ℚ),(6102276069253/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(1302128728201/10000000000000 : ℚ),(651064364101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell101Data) spanValid reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_range_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-155120659459/640000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (62527881052989/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2651276201467/80000000000000 : ℚ), (-9512291258151/25000000000000 : ℚ), (-70339982463229/155000000000000 : ℚ)]
          pairSlope := ![(582811266247/2000000000000 : ℚ), (1653570436567/1562500000000 : ℚ), (729538049347/605468750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1/2 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(23/56 : ℚ), (21/32 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55400235521/400000000000 : ℚ),(692502944013/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2842176411499/10000000000000 : ℚ),(5684352823/20000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-2768068649079/50000000000000 : ℚ), (-11/5 : ℚ), (-5512195018059/25000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (318125959219/1250000000000 : ℚ), (16/5 : ℚ), (822661715939/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-940671439733/40000000000000 : ℚ), (-748575544891/2000000000000 : ℚ), (-143125914630137/310000000000000 : ℚ)]
          pairSlope := ![(992214717501/5000000000000 : ℚ), (37742702567/39062500000 : ℚ), (2763433577467/2421875000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1/2 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(23/56 : ℚ), (21/32 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(12582130223/500000000000 : ℚ),(251642604461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1002217276009/10000000000000 : ℚ),(100221727601/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(795314898047/10000000000000 : ℚ),(6213397641/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2056654289847/10000000000000 : ℚ),(257081786231/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(579865658013/10000000000000 : ℚ),(289932829007/5000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(3851621781587/10000000000000 : ℚ),(962905445397/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-5564061007167/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (15735270696629/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7377916084509/81250000000000 : ℚ), (-9512291258151/25000000000000 : ℚ), (-92607475308489/130000000000000 : ℚ)]
          pairSlope := ![(9853160669821/20312500000000 : ℚ), (1653570436567/1562500000000 : ℚ), (1603787119791/1015625000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (1/2 : ℚ), (5/8 : ℚ)]
          pairUpper := ![(57/112 : ℚ), (21/32 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397432929083/2000000000000 : ℚ),(248395580677/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3576197885597/10000000000000 : ℚ),(1788098942799/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-6445594003413/25000000000000 : ℚ), (-11/5 : ℚ), (-16780004631959/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (4580352713039/6250000000000 : ℚ), (16/5 : ℚ), (5490565503469/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-47623238889167/650000000000000 : ℚ), (-748575544891/2000000000000 : ℚ), (-50486970771563/65000000000000 : ℚ)]
          pairSlope := ![(3760267214333/10156250000000 : ℚ), (37742702567/39062500000 : ℚ), (649323654489/406250000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (1/2 : ℚ), (5/8 : ℚ)]
          pairUpper := ![(57/112 : ℚ), (21/32 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(1171926182437/10000000000000 : ℚ),(585963091219/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76272748327/500000000000 : ℚ),(1525454966541/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2290176356519/10000000000000 : ℚ),(57254408913/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1372641375867/5000000000000 : ℚ),(549056550347/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(57580027763/500000000000 : ℚ),(1151600555261/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(2734493342171/5000000000000 : ℚ),(5468986684343/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-31239936610257/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (84700119383231/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1353172432129/10000000000000 : ℚ), (-233886208782681/430000000000000 : ℚ), (-1910866593042747/3050000000000000 : ℚ)]
            pairSlope := ![(1761339122179/3125000000000 : ℚ), (882487111891/671875000000 : ℚ), (4317368634467/2978515625000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (17/28 : ℚ), (17/28 : ℚ)]
            pairUpper := ![(55/112 : ℚ), (45/64 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(557856010897/2500000000000 : ℚ),(2231424043589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385000542651/1000000000000 : ℚ),(3850005426511/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-7919775446591/50000000000000 : ℚ), (-11/5 : ℚ), (-9601722334967/25000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (3276707093859/6250000000000 : ℚ), (16/5 : ℚ), (6024148684077/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-4530340580129/40000000000000 : ℚ), (-243166599364697/430000000000000 : ℚ), (-2037979360855499/3050000000000000 : ℚ)]
            pairSlope := ![(1099536523309/2500000000000 : ℚ), (8499410775849/6718750000000 : ℚ), (533958067888/372314453125 : ℚ)]
            pairLower := ![(5/16 : ℚ), (17/28 : ℚ), (17/28 : ℚ)]
            pairUpper := ![(55/112 : ℚ), (45/64 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(179994896513/2500000000000 : ℚ),(719979586053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(349153539453/2000000000000 : ℚ),(872883848633/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(1638353546929/10000000000000 : ℚ),(163835354693/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1506037171019/5000000000000 : ℚ),(3012074342039/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(513609370019/5000000000000 : ℚ),(1027218740039/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-41228607203431/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (4042206780887/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-43898587147979/185000000000000 : ℚ), (-33368402523681/50000000000000 : ℚ), (-7933899443833/10625000000000 : ℚ)]
            pairSlope := ![(914386130861/1156250000000 : ℚ), (9339185337181/6250000000000 : ℚ), (17152679365717/10625000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (37/56 : ℚ)]
            pairUpper := ![(4/7 : ℚ), (3/4 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2944900514529/10000000000000 : ℚ),(294490051453/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2296708398231/5000000000000 : ℚ),(4593416796463/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-2739017720929/10000000000000 : ℚ), (-11/5 : ℚ), (-26520637615667/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (4774862353131/6250000000000 : ℚ), (16/5 : ℚ), (300847557083/250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-40072428118217/185000000000000 : ℚ), (-3586147346849/5000000000000 : ℚ), (-139179825532709/170000000000000 : ℚ)]
            pairSlope := ![(7758654431997/11562500000000 : ℚ), (1859193980329/1250000000000 : ℚ), (17434982754133/10625000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (37/56 : ℚ)]
            pairUpper := ![(4/7 : ℚ), (3/4 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(622504027483/5000000000000 : ℚ),(1245008054967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75342720499/312500000000 : ℚ),(2410967055969/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(477486235313/2000000000000 : ℚ),(1193715588283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3760594463537/10000000000000 : ℚ),(1880297231769/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1668315728341/10000000000000 : ℚ),(834157864171/5000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/2 : ℚ)
        (.split 2 (13/32 : ℚ)
          (.cell
            { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-41323662785983/80000000000000 : ℚ)]
              slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (20240674774529/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-123971096384567/530000000000000 : ℚ), (-174329536751181/305000000000000 : ℚ), (-3354029112788933/3925000000000000 : ℚ)]
              pairSlope := ![(9774507383501/12421875000000 : ℚ), (2578765131397/1906250000000 : ℚ), (215185695685597/122656250000000 : ℚ)]
              pairLower := ![(51/128 : ℚ), (131/208 : ℚ), (79/112 : ℚ)]
              pairUpper := ![(129/224 : ℚ), (45/64 : ℚ), (699/832 : ℚ)]
              anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2951690198997/10000000000000 : ℚ),(1475845099499/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4600153357847/10000000000000 : ℚ),(575019169731/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(274062532099/1250000000000 : ℚ),(2192500256793/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(387126680253/625000000000 : ℚ),(6194026884049/10000000000000 : ℚ)⟩] }
            { offset := ![(-416050303991/5000000000000 : ℚ), (-21407778942129/50000000000000 : ℚ), (-11/5 : ℚ), (-2659180189801/5000000000000 : ℚ)]
              slope := ![(2104918534019/6250000000000 : ℚ), (6491431932699/6250000000000 : ℚ), (16/5 : ℚ), (7535058254471/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-28257204626439/132500000000000 : ℚ), (-365240940038639/610000000000000 : ℚ), (-1502673797476489/1570000000000000 : ℚ)]
              pairSlope := ![(8289266775251/12421875000000 : ℚ), (12508051907039/9531250000000 : ℚ), (22334552630663/12265625000000 : ℚ)]
              pairLower := ![(51/128 : ℚ), (131/208 : ℚ), (79/112 : ℚ)]
              pairUpper := ![(129/224 : ℚ), (45/64 : ℚ), (699/832 : ℚ)]
              anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(194616172201/1000000000000 : ℚ),(1946161722011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2417436536181/10000000000000 : ℚ),(1208718268091/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(3245715966349/10000000000000 : ℚ),(64914319327/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(753505825447/2000000000000 : ℚ),(941882281809/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(263101100693/5000000000000 : ℚ),(526202201387/10000000000000 : ℚ)⟩, ⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1710383169279/10000000000000 : ℚ),(1336236851/7812500000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(1431766929259/2500000000000 : ℚ),(5727067717037/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-51289036771081/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (116118729750111/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-339947368333411/970000000000000 : ℚ), (-201350815255467/290000000000000 : ℚ), (-334964639885329/349000000000000 : ℚ)]
              pairSlope := ![(2288652006263/2273437500000 : ℚ), (6933702715667/4531250000000 : ℚ), (2570519116347/1363281250000 : ℚ)]
              pairLower := ![(123/256 : ℚ), (283/416 : ℚ), (167/224 : ℚ)]
              pairUpper := ![(9/14 : ℚ), (3/4 : ℚ), (45/52 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457937828313/1250000000000 : ℚ),(732700525301/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105562481591/200000000000 : ℚ),(5278124079551/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(6719318352589/10000000000000 : ℚ),(671931835259/1000000000000 : ℚ)⟩] }
            { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-17096090455129/25000000000000 : ℚ)]
              slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (8956682953881/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-330147787270851/970000000000000 : ℚ), (-54428791975607/72500000000000 : ℚ), (-955465038598331/872500000000000 : ℚ)]
              pairSlope := ![(5159339778593/5683593750000 : ℚ), (1735512366471/1132812500000 : ℚ), (217359550601193/109062500000000 : ℚ)]
              pairLower := ![(123/256 : ℚ), (283/416 : ℚ), (167/224 : ℚ)]
              pairUpper := ![(9/14 : ℚ), (3/4 : ℚ), (45/52 : ℚ)]
              anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3108380082749/10000000000000 : ℚ),(12433520331/40000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223917073847/500000000000 : ℚ),(4478341476941/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(478959147287/5000000000000 : ℚ),(38316731783/400000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(3052734813/7812500000 : ℚ),(3907500560641/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(608003843543/2500000000000 : ℚ),(2432015374173/10000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(6296067050763/10000000000000 : ℚ),(1574016762691/2500000000000 : ℚ)⟩] }
          )
        )
        (.split 2 (13/32 : ℚ)
          (.cell
            { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-39230999204107/80000000000000 : ℚ)]
              slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (97911255754697/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-160594620903849/755000000000000 : ℚ), (-368771302196797/710000000000000 : ℚ), (-966688971854379/1075000000000000 : ℚ)]
              pairSlope := ![(8729621426673/11796875000000 : ℚ), (2824634528807/2218750000000 : ℚ), (7604266669623/4199218750000 : ℚ)]
              pairLower := ![(173/448 : ℚ), (17/28 : ℚ), (601/832 : ℚ)]
              pairUpper := ![(71/128 : ℚ), (283/416 : ℚ), (109/128 : ℚ)]
              anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2802214228863/10000000000000 : ℚ),(21892298663/78125000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4450511625213/10000000000000 : ℚ),(2225255812607/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(4088515520333/10000000000000 : ℚ),(2044257760167/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
            { offset := ![(-416050303991/5000000000000 : ℚ), (-21407778942129/50000000000000 : ℚ), (-11/5 : ℚ), (-25031400359237/50000000000000 : ℚ)]
              slope := ![(2104918534019/6250000000000 : ℚ), (6491431932699/6250000000000 : ℚ), (16/5 : ℚ), (7228215014373/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-288245069908941/1510000000000000 : ℚ), (-1140972699447151/2130000000000000 : ℚ), (-109158748635417/107500000000000 : ℚ)]
              pairSlope := ![(1821464232903/2949218750000 : ℚ), (80932497535981/66562500000000 : ℚ), (3182431578651/1679687500000 : ℚ)]
              pairLower := ![(173/448 : ℚ), (17/28 : ℚ), (601/832 : ℚ)]
              pairUpper := ![(71/128 : ℚ), (283/416 : ℚ), (109/128 : ℚ)]
              anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(194616172201/1000000000000 : ℚ),(1946161722011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1137790925419/5000000000000 : ℚ),(2275581850839/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(3245715966349/10000000000000 : ℚ),(64914319327/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1807053753593/5000000000000 : ℚ),(3614107507187/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(119013956711/2500000000000 : ℚ),(95211165369/2000000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(3531861513479/10000000000000 : ℚ),(88296537837/250000000000 : ℚ)⟩]
              upperPowers := ![⟨(9480578321/62500000000 : ℚ),(1516892531361/10000000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(5979885804749/10000000000000 : ℚ),(23919543219/40000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-78771517253/128000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (113133366952793/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-454340936702687/1390000000000000 : ℚ), (-41031163026299/63750000000000 : ℚ), (-955715592220037/955000000000000 : ℚ)]
              pairSlope := ![(2612525452243/2714843750000 : ℚ), (9296891177119/6375000000000 : ℚ), (28878732058059/14921875000000 : ℚ)]
              pairLower := ![(421/896 : ℚ), (37/56 : ℚ), (1265/1664 : ℚ)]
              pairUpper := ![(5/8 : ℚ), (19/26 : ℚ), (7/8 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70331711833/200000000000 : ℚ),(3516585591651/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5142425770581/10000000000000 : ℚ),(2571212885291/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(125293556491/1000000000000 : ℚ),(1252935564911/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(470519156493/1000000000000 : ℚ),(4705191564931/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
            { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-16300945830877/25000000000000 : ℚ)]
              slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (1733632121599/1250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-218076026374569/695000000000000 : ℚ), (-7303437071071/10625000000000 : ℚ), (-1097769590223291/955000000000000 : ℚ)]
              pairSlope := ![(9313265775037/10859375000000 : ℚ), (30646348568563/21250000000000 : ℚ), (30726519563077/14921875000000 : ℚ)]
              pairLower := ![(421/896 : ℚ), (37/56 : ℚ), (1265/1664 : ℚ)]
              pairUpper := ![(5/8 : ℚ), (19/26 : ℚ), (7/8 : ℚ)]
              anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592761666577/2000000000000 : ℚ),(1481904166443/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4334080303997/10000000000000 : ℚ),(2167040151999/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(445950936303/5000000000000 : ℚ),(891901872607/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(1039774255083/2500000000000 : ℚ),(4159097020333/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(3665192671619/10000000000000 : ℚ),(183259633581/500000000000 : ℚ)⟩, ⟨(6522675448261/10000000000000 : ℚ),(3261337724131/5000000000000 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell110Data) spanValid reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 2 (5/16 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (1/2 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-40370842244051/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (99712129599137/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4923293482921/23600000000000 : ℚ), (-217319222466621/530000000000000 : ℚ), (-1354814364921717/1310000000000000 : ℚ)]
          pairSlope := ![(14034594895349/18437500000000 : ℚ), (9136748261277/8281250000000 : ℚ), (40597544870961/20468750000000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (55/104 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (21/32 : ℚ), (755/832 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2883631588859/10000000000000 : ℚ),(144181579443/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4532369527233/10000000000000 : ℚ),(2266184763617/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(7656229966877/10000000000000 : ℚ),(3828114983439/5000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-453425821749/625000000000 : ℚ), (-11/5 : ℚ), (-25879683935949/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (9328137447933/6250000000000 : ℚ), (16/5 : ℚ), (1479148613711/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-111344435361201/590000000000000 : ℚ), (-108028022348537/265000000000000 : ℚ), (-391533430039829/327500000000000 : ℚ)]
          pairSlope := ![(11881910676629/18437500000000 : ℚ), (16844978521787/16562500000000 : ℚ), (43497699662989/20468750000000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (55/104 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (21/32 : ℚ), (755/832 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3297642339991/10000000000000 : ℚ),(412205292499/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235269853963/1000000000000 : ℚ),(2352698539631/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2332034361983/5000000000000 : ℚ),(4664068723967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3697871534277/10000000000000 : ℚ),(1848935767139/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1302128728201/10000000000000 : ℚ),(651064364101/5000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1832211521357/2500000000000 : ℚ),(7328846085429/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-36252345644281/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (93112854027347/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1111732818883/6600000000000 : ℚ), (-48456401146289/135000000000000 : ℚ), (-889679398537543/830000000000000 : ℚ)]
          pairSlope := ![(345280708579/515625000000 : ℚ), (1070691737687/1054687500000 : ℚ), (39434824688779/19453125000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1/2 : ℚ), (159/208 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (131/208 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161840828769/625000000000 : ℚ),(517890652061/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1058100613947/2500000000000 : ℚ),(4232402455789/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(2388569734501/5000000000000 : ℚ),(4777139469003/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-453425821749/625000000000 : ℚ), (-11/5 : ℚ), (-22833908949519/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (9328137447933/6250000000000 : ℚ), (16/5 : ℚ), (6785728147513/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-6082806675631/41250000000000 : ℚ), (-31437070443487/90000000000000 : ℚ), (-258555471583721/207500000000000 : ℚ)]
          pairSlope := ![(1416075630137/2578125000000 : ℚ), (161057672971/175781250000 : ℚ), (21241156090843/9726562500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1/2 : ℚ), (159/208 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (131/208 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3297642339991/10000000000000 : ℚ),(412205292499/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4151619809/20000000000 : ℚ),(2075809904501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2332034361983/5000000000000 : ℚ),(4664068723967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(848216018439/2500000000000 : ℚ),(3392864073757/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(4233193552067/10000000000000 : ℚ),(1058298388017/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(41447778481/250000000000 : ℚ),(1657911139241/10000000000000 : ℚ)⟩, ⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(7501063719889/10000000000000 : ℚ),(750106371989/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/2 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-54475485083457/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (120659102149201/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-209512479144787/565000000000000 : ℚ), (-217319222466621/530000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(943384445479/882812500000 : ℚ), (9136748261277/8281250000000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(29/64 : ℚ), (55/104 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (21/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(972776519347/2500000000000 : ℚ),(3891106077389/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1096900928629/2000000000000 : ℚ),(2742252321573/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-15834819873197/10000000000000 : ℚ), (-11/5 : ℚ), (-36676408694681/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (3190644539581/1250000000000 : ℚ), (16/5 : ℚ), (1879829443951/1250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-82682765811469/226000000000000 : ℚ), (-108028022348537/265000000000000 : ℚ), (-1113662275869/625000000000 : ℚ)]
          pairSlope := ![(17350061174747/17656250000000 : ℚ), (16844978521787/16562500000000 : ℚ), (1738662275869/625000000000 : ℚ)]
          pairLower := ![(29/64 : ℚ), (55/104 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (21/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3598822698453/5000000000000 : ℚ),(7197645396907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1667109486121/5000000000000 : ℚ),(3334218972243/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(997076418619/1250000000000 : ℚ),(7976611348953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4699573609877/10000000000000 : ℚ),(2349786804939/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(1302128728201/10000000000000 : ℚ),(651064364101/5000000000000 : ℚ)⟩, ⟨(6522675448261/10000000000000 : ℚ),(3261337724131/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-47558884775161/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (110671062515673/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-23184991374297/80000000000000 : ℚ), (-48456401146289/135000000000000 : ℚ), (-16132604711/10937500000 : ℚ)]
          pairSlope := ![(460053581113/500000000000 : ℚ), (1070691737687/1054687500000 : ℚ), (27070104711/10937500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (1/2 : ℚ), (367/416 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (131/208 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212316449889/625000000000 : ℚ),(135882527929/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5030502841621/10000000000000 : ℚ),(2515251420811/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(7084757954199/10000000000000 : ℚ),(35423789771/50000000000 : ℚ)⟩]
          upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-15834819873197/10000000000000 : ℚ), (-11/5 : ℚ), (-6263222061311/10000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (3190644539581/1250000000000 : ℚ), (16/5 : ℚ), (337266253377/250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-11006992494611/40000000000000 : ℚ), (-31437070443487/90000000000000 : ℚ), (-1974002276693/1093750000000 : ℚ)]
          pairSlope := ![(203795978303/250000000000 : ℚ), (161057672971/175781250000 : ℚ), (3067752276693/1093750000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (1/2 : ℚ), (367/416 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (131/208 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3598822698453/5000000000000 : ℚ),(7197645396907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355864889847/1250000000000 : ℚ),(2846919118777/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(997076418619/1250000000000 : ℚ),(7976611348953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1053957041803/2500000000000 : ℚ),(4215828167213/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(1339253355789/2000000000000 : ℚ),(3348133389473/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1110Data) spanValid reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-52851812750447/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (118357966702943/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-145500513383887/395000000000000 : ℚ), (-174329536751181/305000000000000 : ℚ), (-785118674126327/678500000000000 : ℚ)]
            pairSlope := ![(6429306784411/6171875000000 : ℚ), (2578765131397/1906250000000 : ℚ), (224966031985331/106015625000000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (131/208 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (45/64 : ℚ), (1531/1664 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3775129482173/10000000000000 : ℚ),(1887564741087/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2689953788703/5000000000000 : ℚ),(5379907577407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(5480464117459/10000000000000 : ℚ),(274023205873/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(79526183151/100000000000 : ℚ),(7952618315101/10000000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-45663325271473/50000000000000 : ℚ), (-11/5 : ℚ), (-708149902157/1000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (10927610441219/6250000000000 : ℚ), (16/5 : ℚ), (9174353651717/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-57024159297661/158000000000000 : ℚ), (-365240940038639/610000000000000 : ℚ), (-18468397668113623/13570000000000000 : ℚ)]
            pairSlope := ![(11702670994273/12343750000000 : ℚ), (12508051907039/9531250000000 : ℚ), (122540694410043/53007812500000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (131/208 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (45/64 : ℚ), (1531/1664 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(2075605694157/5000000000000 : ℚ),(830242277663/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3218863191621/10000000000000 : ℚ),(1609431595811/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(5463805220609/10000000000000 : ℚ),(546380522061/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2293588412929/5000000000000 : ℚ),(4587176825859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(248340963647/500000000000 : ℚ),(4966819272941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(3830010673943/5000000000000 : ℚ),(7660021347887/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-62393146908033/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (131542072298307/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-704524440534063/1430000000000000 : ℚ), (-201350815255467/290000000000000 : ℚ), (-1836994103261941/1490000000000000 : ℚ)]
            pairSlope := ![(3476470834977/2792968750000 : ℚ), (6933702715667/4531250000000 : ℚ), (205531942182567/93125000000000 : ℚ)]
            pairLower := ![(71/128 : ℚ), (283/416 : ℚ), (93/112 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (3/4 : ℚ), (97/104 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1114163337643/2500000000000 : ℚ),(4456653350573/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1494796276117/2500000000000 : ℚ),(5979185104469/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(5997614477607/10000000000000 : ℚ),(749701809701/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(2064051812211/2500000000000 : ℚ),(1651241449769/2000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-10555065075451/10000000000000 : ℚ), (-11/5 : ℚ), (-42950341909659/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (96568118269/50000000000 : ℚ), (16/5 : ℚ), (10477003273197/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-722538555606093/1430000000000000 : ℚ), (-54428791975607/72500000000000 : ℚ), (-1091244858533857/745000000000000 : ℚ)]
            pairSlope := ![(3307937280249/2792968750000 : ℚ), (1735512366471/1132812500000 : ℚ), (1766710971753/727539062500 : ℚ)]
            pairLower := ![(71/128 : ℚ), (283/416 : ℚ), (93/112 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (3/4 : ℚ), (97/104 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(1199439213119/2500000000000 : ℚ),(4797756852477/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97614413431/250000000000 : ℚ),(3904576537241/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(1508876847953/2500000000000 : ℚ),(6035507391813/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2619250818299/5000000000000 : ℚ),(5238501636599/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9480578321/62500000000 : ℚ),(1516892531361/10000000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(5516298550597/10000000000000 : ℚ),(2758149275299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(851785601447/2500000000000 : ℚ),(3407142405789/10000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(8001342554821/10000000000000 : ℚ),(4000671277411/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-66242981043649/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (136650752877639/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-85292248260727/157000000000000 : ℚ), (-174329536751181/305000000000000 : ℚ), (-10446638826849/6875000000000 : ℚ)]
            pairSlope := ![(3254931531999/2453125000000 : ℚ), (2578765131397/1906250000000 : ℚ), (17321638826849/6875000000000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (131/208 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(167/224 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1182910375779/2500000000000 : ℚ),(4731641503117/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3105698929037/5000000000000 : ℚ),(248455914323/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-84216213872667/50000000000000 : ℚ), (-11/5 : ℚ), (-920989399159/1000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (16644933990659/6250000000000 : ℚ), (16/5 : ℚ), (10991057038751/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-889248145474563/1570000000000000 : ℚ), (-365240940038639/610000000000000 : ℚ), (-6420561025981/3437500000000 : ℚ)]
            pairSlope := ![(78735629749/61328125000 : ℚ), (12508051907039/9531250000000 : ℚ), (9858061025981/3437500000000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (131/208 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(167/224 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(957002430371/1250000000000 : ℚ),(7656019442969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4186315450721/10000000000000 : ℚ),(2093157725361/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(8322466995329/10000000000000 : ℚ),(832246699533/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8792845631/16000000000 : ℚ),(343470532461/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41447778481/250000000000 : ℚ),(1657911139241/10000000000000 : ℚ)⟩, ⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(7183411135433/10000000000000 : ℚ),(3591705567717/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3052734813/7812500000 : ℚ),(3907500560641/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-2996712800943/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (29556475626997/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1873420721996509/2810000000000000 : ℚ), (-201350815255467/290000000000000 : ℚ), (-368184358643/237500000000 : ℚ)]
            pairSlope := ![(16511345262419/10976562500000 : ℚ), (6933702715667/4531250000000 : ℚ), (605684358643/237500000000 : ℚ)]
            pairLower := ![(161/256 : ℚ), (283/416 : ℚ), (205/224 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214050914353/400000000000 : ℚ),(2675636429413/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6717380824317/10000000000000 : ℚ),(3358690412159/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-87697582769673/50000000000000 : ℚ), (-11/5 : ℚ), (-26569629113493/25000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (3422996941343/1250000000000 : ℚ), (16/5 : ℚ), (12128181076961/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-2017089206309183/2810000000000000 : ℚ), (-54428791975607/72500000000000 : ℚ), (-2269924196163/1187500000000 : ℚ)]
            pairSlope := ![(16485406969073/10976562500000 : ℚ), (1735512366471/1132812500000 : ℚ), (3457424196163/1187500000000 : ℚ)]
            pairLower := ![(161/256 : ℚ), (283/416 : ℚ), (205/224 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(3986253762257/5000000000000 : ℚ),(1594501504903/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4830841656997/10000000000000 : ℚ),(2415420828499/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(8557492353357/10000000000000 : ℚ),(4278746176679/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75801131731/125000000000 : ℚ),(6064090538481/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2267122119969/10000000000000 : ℚ),(226712211997/1000000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(3765205644227/5000000000000 : ℚ),(1506082257691/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-48808011728907/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (112512088596633/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-323685245067359/1010000000000000 : ℚ), (-368771302196797/710000000000000 : ℚ), (-1463088070703231/1230000000000000 : ℚ)]
            pairSlope := ![(3762760466269/3945312500000 : ℚ), (2824634528807/2218750000000 : ℚ), (31114461115517/14414062500000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (17/28 : ℚ), (339/416 : ℚ)]
            pairUpper := ![(161/256 : ℚ), (283/416 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3486286552063/10000000000000 : ℚ),(3404576711/9765625000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5114185845301/10000000000000 : ℚ),(2557092922651/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(2847819865317/5000000000000 : ℚ),(1139127946127/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-45663325271473/50000000000000 : ℚ), (-11/5 : ℚ), (-32275258140771/50000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (10927610441219/6250000000000 : ℚ), (16/5 : ℚ), (8608360780651/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-302765138573/986328125000 : ℚ), (-1140972699447151/2130000000000000 : ℚ), (-576129406562137/410000000000000 : ℚ)]
            pairSlope := ![(1673946695701/1972656250000 : ℚ), (80932497535981/66562500000000 : ℚ), (2836927343341/1201171875000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (17/28 : ℚ), (339/416 : ℚ)]
            pairUpper := ![(161/256 : ℚ), (283/416 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(2075605694157/5000000000000 : ℚ),(830242277663/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(183382148527/625000000000 : ℚ),(2934114376433/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(5463805220609/10000000000000 : ℚ),(546380522061/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172167215613/400000000000 : ℚ),(2152090195163/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(832310666511/10000000000000 : ℚ),(52019416657/625000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(2597229820087/5000000000000 : ℚ),(207778385607/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2267122119969/10000000000000 : ℚ),(226712211997/1000000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(3906580901629/5000000000000 : ℚ),(7813161803259/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-2341502451639/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (126309485250971/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-305719206960079/690000000000000 : ℚ), (-41031163026299/63750000000000 : ℚ), (-37849037710639/30000000000000 : ℚ)]
            pairSlope := ![(3136100996273/2695312500000 : ℚ), (9296891177119/6375000000000 : ℚ), (1574258666773/703125000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (37/56 : ℚ), (699/832 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (19/26 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(167250175117/400000000000 : ℚ),(2090627188963/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143533505967/250000000000 : ℚ),(5741340238681/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(387126680253/625000000000 : ℚ),(6194026884049/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-10555065075451/10000000000000 : ℚ), (-11/5 : ℚ), (-19938903283193/25000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (96568118269/50000000000 : ℚ), (16/5 : ℚ), (9955779459107/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-38518219421449/86250000000000 : ℚ), (-7303437071071/10625000000000 : ℚ), (-50775185563861/33750000000000 : ℚ)]
            pairSlope := ![(5865610557107/5390625000000 : ℚ), (30646348568563/21250000000000 : ℚ), (31291073250307/12656250000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (37/56 : ℚ), (699/832 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (19/26 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(1199439213119/2500000000000 : ℚ),(4797756852477/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3625255142397/10000000000000 : ℚ),(1812627571199/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(1508876847953/2500000000000 : ℚ),(6035507391813/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4977889729553/10000000000000 : ℚ),(2488944864777/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1339009438293/10000000000000 : ℚ),(669504719147/5000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(1431766929259/2500000000000 : ℚ),(5727067717037/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(602979633779/2000000000000 : ℚ),(47107783889/156250000000 : ℚ)⟩, ⟨(3665192671619/10000000000000 : ℚ),(183259633581/500000000000 : ℚ)⟩, ⟨(325362934067/400000000000 : ℚ),(2033518337919/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-59754340080747/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (127974006154511/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-173827794617631/380000000000000 : ℚ), (-368771302196797/710000000000000 : ℚ), (-1316982887899/859375000000 : ℚ)]
            pairSlope := ![(7068449017133/5937500000000 : ℚ), (2824634528807/2218750000000 : ℚ), (2176357887899/859375000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (17/28 : ℚ), (755/832 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (283/416 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4268167148623/10000000000000 : ℚ),(266760446789/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23268001119/40000000000 : ℚ),(5817000279751/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(7656229966877/10000000000000 : ℚ),(3828114983439/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-84216213872667/50000000000000 : ℚ), (-11/5 : ℚ), (-40843989351591/50000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (16644933990659/6250000000000 : ℚ), (16/5 : ℚ), (10120993144707/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-176249567493037/380000000000000 : ℚ), (-1140972699447151/2130000000000000 : ℚ), (-22693750889423/12031250000000 : ℚ)]
            pairSlope := ![(6652399510617/5937500000000 : ℚ), (80932497535981/66562500000000 : ℚ), (34725000889423/12031250000000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (17/28 : ℚ), (755/832 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (283/416 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(957002430371/1250000000000 : ℚ),(7656019442969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(928272485263/2500000000000 : ℚ),(3713089941053/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(8322466995329/10000000000000 : ℚ),(832246699533/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5060496572353/10000000000000 : ℚ),(2530248286177/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1339009438293/10000000000000 : ℚ),(669504719147/5000000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(1832211521357/2500000000000 : ℚ),(7328846085429/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-68891540026747/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (140102786163131/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-797934786067599/1370000000000000 : ℚ), (-41031163026299/63750000000000 : ℚ), (-16225336903687/10390625000000 : ℚ)]
            pairSlope := ![(7390638678913/5351562500000 : ℚ), (9296891177119/6375000000000 : ℚ), (26615961903687/10390625000000 : ℚ)]
            pairLower := ![(535/896 : ℚ), (37/56 : ℚ), (1531/1664 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (19/26 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4920824287623/10000000000000 : ℚ),(615103035953/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159207711549/250000000000 : ℚ),(6368308461961/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1210865424381/5000000000000 : ℚ),(2421730848763/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(79526183151/100000000000 : ℚ),(7952618315101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-87697582769673/50000000000000 : ℚ), (-11/5 : ℚ), (-48198856800399/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (3422996941343/1250000000000 : ℚ), (16/5 : ℚ), (11341233230181/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-210115149331571/342500000000000 : ℚ), (-7303437071071/10625000000000 : ℚ), (-20029097477469/10390625000000 : ℚ)]
            pairSlope := ![(14438684126251/10703125000000 : ℚ), (30646348568563/21250000000000 : ℚ), (30419722477469/10390625000000 : ℚ)]
            pairLower := ![(535/896 : ℚ), (37/56 : ℚ), (1531/1664 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (19/26 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(3986253762257/5000000000000 : ℚ),(1594501504903/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(219085712729/500000000000 : ℚ),(4381714254581/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(8557492353357/10000000000000 : ℚ),(4278746176679/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(567061661509/1000000000000 : ℚ),(5670616615091/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(960100013691/5000000000000 : ℚ),(1920200027383/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(3830010673943/5000000000000 : ℚ),(7660021347887/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(3665192671619/10000000000000 : ℚ),(183259633581/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1111Data) spanValid reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_range_split 2 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_range_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_range_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_range_split 2 cell0Proof cell1Proof

theorem certified : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/10
      let c : ℝ := 27/200
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,1,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/10:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(27/200:ℝ) := by norm_num [reserve]
  have hpL : (span.lower:ℝ)=(11/4:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.lower]
  have hpU : (span.upper:ℝ)=(16/5:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.upper]
  simpa only [HlawkaDualHalfClosedTree.CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta30HigherFacesThirdPart000
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/10
      let c : ℝ := 27/200
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  exact HlawkaHalfEta30HigherFacesThirdPart000.checkedPacket

#print axioms solution
