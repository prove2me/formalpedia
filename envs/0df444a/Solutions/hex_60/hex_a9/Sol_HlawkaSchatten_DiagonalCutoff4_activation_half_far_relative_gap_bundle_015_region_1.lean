-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_015_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:34:35.47668+00:00
-- url     : https://prove2.me/submissions/18bf099a-2f7e-4694-8699-2395ca222493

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
namespace HlawkaHalfFarEta12CoverPart049
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 0 (31/32 : ℚ)) 3 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ)) 0 (63/64 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/32 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/32 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (7/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (7/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.cell
    { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-64110468801/40000000000000 : ℚ)]
      slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (1344091905873/40000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-149161576661/1030000000000000 : ℚ), (2634675036801/9770000000000000 : ℚ), (-1836099040453271/1490000000000000 : ℚ)]
      pairSlope := ![(-28836654861/1005859375000 : ℚ), (-285687041563/38164062500000 : ℚ), (25721383874979/11640625000000 : ℚ)]
      pairLower := ![(-7/58 : ℚ), (-1/14 : ℚ), (27/32 : ℚ)]
      pairUpper := ![(-113/22272 : ℚ), (39/1408 : ℚ), (1553/1664 : ℚ)]
      anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2357002529/2500000000000 : ℚ),(9428010117/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124452954247/10000000000000 : ℚ),(15556619281/1250000000000 : ℚ)⟩]
      lowerPowers := ![⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(398329/625000000000 : ℚ),(1274653/2000000000000 : ℚ)⟩, ⟨(12464569/200000000000 : ℚ),(623228451/10000000000000 : ℚ)⟩, ⟨(8299443279271/10000000000000 : ℚ),(1037430409909/1250000000000 : ℚ)⟩] }
    { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-116016248261/80000000000000 : ℚ)]
      slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (2406570742829/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-3357165504617/25750000000000000 : ℚ), (1145597238657/4885000000000000 : ℚ), (-1878982646199887/1490000000000000 : ℚ)]
      pairSlope := ![(-2594422002633/100585937500000 : ℚ), (-502687706521/76328125000000 : ℚ), (26044688116473/11640625000000 : ℚ)]
      pairLower := ![(-7/58 : ℚ), (-1/14 : ℚ), (27/32 : ℚ)]
      pairUpper := ![(-113/22272 : ℚ), (39/1408 : ℚ), (1553/1664 : ℚ)]
      anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4143437437/5000000000000 : ℚ),(66294999/80000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109389579219/10000000000000 : ℚ),(5469478961/500000000000 : ℚ)⟩]
      lowerPowers := ![⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(4893593/10000000000000 : ℚ),(2446797/5000000000000 : ℚ)⟩, ⟨(130229801/2500000000000 : ℚ),(104183841/2000000000000 : ℚ)⟩, ⟨(8270844731173/10000000000000 : ℚ),(4135422365587/5000000000000 : ℚ)⟩] }
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/4 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 1 (1/4 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 0 (125/128 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-74052255121/40000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (7359014576637/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-168122779149/238750000000000 : ℚ), (-11244131329111/91610000000000000 : ℚ), (-298647153859/195312500000 : ℚ)]
          pairSlope := ![(-4949223963/186523437500 : ℚ), (-983649073679/89462890625000 : ℚ), (493959653859/195312500000 : ℚ)]
          pairLower := ![(-17/173 : ℚ), (-44/701 : ℚ), (2011/2176 : ℚ)]
          pairUpper := ![(-81/2768 : ℚ), (-3/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2722509379/2500000000000 : ℚ),(10890037517/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27255609543/2000000000000 : ℚ),(34069511929/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19032139367/10000000000000 : ℚ),(2379017421/1250000000000 : ℚ)⟩, ⟨(177310151/312500000000 : ℚ),(5673924833/10000000000000 : ℚ)⟩, ⟨(8082274285017/10000000000000 : ℚ),(4041137142509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(722871527/10000000000000 : ℚ),(90358941/1250000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-134365442047/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (2642279515051/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-603979212891/955000000000000 : ℚ), (-39355608943/366440000000000 : ℚ), (-6750460840223/4296875000000 : ℚ)]
          pairSlope := ![(-2827116793437/119375000000000 : ℚ), (-1714498909871/178925781250000 : ℚ), (11047335840223/4296875000000 : ℚ)]
          pairLower := ![(-17/173 : ℚ), (-44/701 : ℚ), (2011/2176 : ℚ)]
          pairUpper := ![(-81/2768 : ℚ), (-3/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9597531573/10000000000000 : ℚ),(4798765787/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1501295179/125000000000 : ℚ),(120103614321/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3389516449/2000000000000 : ℚ),(8473791123/5000000000000 : ℚ)⟩, ⟨(4940493257/10000000000000 : ℚ),(2470246629/5000000000000 : ℚ)⟩, ⟨(4025235072921/5000000000000 : ℚ),(8050470145843/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151466669/2500000000000 : ℚ),(605866677/10000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-3301240437687/200000000000000 : ℚ), (-276483895129877/200000000000000 : ℚ), (-17/10 : ℚ), (-991078616407/200000000000000 : ℚ)]
          slope := ![(-29179250517807/200000000000000 : ℚ), (474075272569689/200000000000000 : ℚ), (27/10 : ℚ), (13678837017723/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(69767740989/940000000000000 : ℚ), (24305257086561/499550000000000000 : ℚ), (-19049692924261/12407226562500 : ℚ)]
          pairSlope := ![(-751017960613/117500000000000 : ℚ), (240735006457/487841796875000 : ℚ), (31456919486761/12407226562500 : ℚ)]
          pairLower := ![(-79/1384 : ℚ), (-257/11216 : ℚ), (32275/34816 : ℚ)]
          pairUpper := ![(15/1384 : ℚ), (39/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(2032969817131/2500000000000 : ℚ),(325275170741/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29149371069/10000000000000 : ℚ),(2914937107/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8779171714253/10000000000000 : ℚ),(4389585857127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15831987289/625000000000 : ℚ),(2026494373/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4390618501/10000000000000 : ℚ),(2195309251/5000000000000 : ℚ)⟩, ⟨(186735477/5000000000000 : ℚ),(74694191/2000000000000 : ℚ)⟩, ⟨(4074796485683/5000000000000 : ℚ),(8149592971367/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2473711/500000000000 : ℚ),(49474221/10000000000000 : ℚ)⟩, ⟨(12464569/200000000000 : ℚ),(623228451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1247533361099/80000000000000 : ℚ), (-113411168941627/80000000000000 : ℚ), (-7/4 : ℚ), (-366273849771/80000000000000 : ℚ)]
          slope := ![(-10910105418641/80000000000000 : ℚ), (192403555532529/80000000000000 : ℚ), (11/4 : ℚ), (5001805326221/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(940492857/14687500000000 : ℚ), (20234757774123/499550000000000000 : ℚ), (-19573667806867/12407226562500 : ℚ)]
          pairSlope := ![(-32571610811/5875000000000 : ℚ), (408111360437/975683593750000 : ℚ), (31980894369367/12407226562500 : ℚ)]
          pairLower := ![(-79/1384 : ℚ), (-257/11216 : ℚ), (32275/34816 : ℚ)]
          pairUpper := ![(15/1384 : ℚ), (39/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(8100797781543/10000000000000 : ℚ),(1012599722693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26162417839/10000000000000 : ℚ),(327030223/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8745616160569/10000000000000 : ℚ),(874561616057/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45470957511/2000000000000 : ℚ),(56838696889/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3804961381/10000000000000 : ℚ),(1902480691/5000000000000 : ℚ)⟩, ⟨(38651967/1250000000000 : ℚ),(309215737/10000000000000 : ℚ)⟩, ⟨(1014846364931/1250000000000 : ℚ),(8118770919449/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39457241/10000000000000 : ℚ),(19728621/5000000000000 : ℚ)⟩, ⟨(130229801/2500000000000 : ℚ),(104183841/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-298976243919/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (6431983843113/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-42686228075167/54332500000000000 : ℚ), (-708070137343/2984500000000000 : ℚ), (-292362798919/191406250000 : ℚ)]
          pairSlope := ![(-74940534106877/2716625000000000 : ℚ), (-40585356981/2914550781250 : ℚ), (483769048919/191406250000 : ℚ)]
          pairLower := ![(-23/232 : ℚ), (-8/117 : ℚ), (591/640 : ℚ)]
          pairUpper := ![(-353/11120 : ℚ), (-19/1024 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8793418937/10000000000000 : ℚ),(4396709469/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119110811909/10000000000000 : ℚ),(11911081191/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19491604833/10000000000000 : ℚ),(9745802417/5000000000000 : ℚ)⟩, ⟨(7148931539/10000000000000 : ℚ),(357446577/500000000000 : ℚ)⟩, ⟨(8064923804323/10000000000000 : ℚ),(2016230951081/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(450275983/5000000000000 : ℚ),(900551967/10000000000000 : ℚ)⟩, ⟨(211263679/10000000000000 : ℚ),(660199/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-108067754897/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (460059698461/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-38382579227743/54332500000000000 : ℚ), (-6239639272533/29845000000000000 : ℚ), (-171643821513/109375000000 : ℚ)]
          pairSlope := ![(-535527270603/21733000000000 : ℚ), (-88897332771/7286376953125 : ℚ), (281018821513/109375000000 : ℚ)]
          pairLower := ![(-23/232 : ℚ), (-8/117 : ℚ), (591/640 : ℚ)]
          pairUpper := ![(-353/11120 : ℚ), (-19/1024 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1929781337/2500000000000 : ℚ),(7719125349/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104559022377/10000000000000 : ℚ),(52279511189/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3472878473/2000000000000 : ℚ),(8682196183/5000000000000 : ℚ)⟩, ⟨(6251530357/10000000000000 : ℚ),(3125765179/5000000000000 : ℚ)⟩, ⟨(125513566397/156250000000 : ℚ),(8032868249409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37893287/500000000000 : ℚ),(757865741/10000000000000 : ℚ)⟩, ⟨(173080253/10000000000000 : ℚ),(86540127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-768732174383/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (11656823457753/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-17301170360661/1157410000000000000 : ℚ), (7401625655531/162895000000000000 : ℚ), (-101090151413031591/69082000000000000 : ℚ)]
            pairSlope := ![(-18408393824911/2260566406250000 : ℚ), (-464778373059/636308593750000 : ℚ), (8290277505577/3373144531250 : ℚ)]
            pairLower := ![(-215/3712 : ℚ), (-53/1872 : ℚ), (47427/51200 : ℚ)]
            pairUpper := ![(-131/71168 : ℚ), (119/5632 : ℚ), (1051/1088 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22609769833/10000000000000 : ℚ),(11304884917/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215867101069/10000000000000 : ℚ),(21586710107/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2283559509/5000000000000 : ℚ),(4567119019/10000000000000 : ℚ)⟩, ⟨(26447161/400000000000 : ℚ),(330589513/5000000000000 : ℚ)⟩, ⟨(4066402614991/5000000000000 : ℚ),(8132805229983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(412537/10000000000000 : ℚ),(206269/5000000000000 : ℚ)⟩, ⟨(75011467/2500000000000 : ℚ),(300045869/10000000000000 : ℚ)⟩, ⟨(569258249709/625000000000 : ℚ),(1821626399069/2000000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-11310704399/3200000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (4242429404521/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-750555903117/57870500000000000 : ℚ), (3079666935771/81447500000000000 : ℚ), (-129719933572684661/86352500000000000 : ℚ)]
            pairSlope := ![(-7982402821909/1130283203125000 : ℚ), (-98399761317/159077148437500 : ℚ), (16841078750723/6746289062500 : ℚ)]
            pairLower := ![(-215/3712 : ℚ), (-53/1872 : ℚ), (47427/51200 : ℚ)]
            pairUpper := ![(-131/71168 : ℚ), (119/5632 : ℚ), (1051/1088 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(807907457/400000000000 : ℚ),(10098843213/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38567540041/2000000000000 : ℚ),(96418850103/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3960808579/10000000000000 : ℚ),(198040429/500000000000 : ℚ)⟩, ⟨(553245091/10000000000000 : ℚ),(138311273/2500000000000 : ℚ)⟩, ⟨(1012717160837/1250000000000 : ℚ),(8101737286697/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(301101/10000000000000 : ℚ),(150551/5000000000000 : ℚ)⟩, ⟨(247418327/10000000000000 : ℚ),(30927291/1250000000000 : ℚ)⟩, ⟨(1818477795583/2000000000000 : ℚ),(2273097244479/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-959521003823/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (13402956233259/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3847868020901/90297187500000000 : ℚ), (7401625655531/162895000000000000 : ℚ), (-297744257024/184228515625 : ℚ)]
            pairSlope := ![(-5352238407059/1128714843750000 : ℚ), (-464778373059/636308593750000 : ℚ), (481972772649/184228515625 : ℚ)]
            pairLower := ![(-353/7424 : ℚ), (-53/1872 : ℚ), (98627/102400 : ℚ)]
            pairUpper := ![(47/5560 : ℚ), (119/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28221205993/10000000000000 : ℚ),(14110602997/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31025361651/1250000000000 : ℚ),(248202893209/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2680829561/10000000000000 : ℚ),(1340414781/5000000000000 : ℚ)⟩, ⟨(26447161/400000000000 : ℚ),(330589513/5000000000000 : ℚ)⟩, ⟨(9036054454701/10000000000000 : ℚ),(4518027227351/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(25290783/10000000000000 : ℚ),(790337/312500000000 : ℚ)⟩, ⟨(75011467/2500000000000 : ℚ),(300045869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-354398635357/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4897990707929/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(701974448813/19263400000000000 : ℚ), (3079666935771/81447500000000000 : ℚ), (-612434026867/368457031250 : ℚ)]
            pairSlope := ![(-1533250464459/376238281250000 : ℚ), (-98399761317/159077148437500 : ℚ), (980891058117/368457031250 : ℚ)]
            pairLower := ![(-353/7424 : ℚ), (-53/1872 : ℚ), (98627/102400 : ℚ)]
            pairUpper := ![(47/5560 : ℚ), (119/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12657094119/5000000000000 : ℚ),(25314188239/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222635941269/10000000000000 : ℚ),(22263594127/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2302109839/10000000000000 : ℚ),(28776373/125000000000 : ℚ)⟩, ⟨(553245091/10000000000000 : ℚ),(138311273/2500000000000 : ℚ)⟩, ⟨(4509554470941/5000000000000 : ℚ),(9019108941883/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3984221/2000000000000 : ℚ),(9960553/5000000000000 : ℚ)⟩, ⟨(247418327/10000000000000 : ℚ),(30927291/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 0 (125/128 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-366080414367/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (7306585263621/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-34772750418019/68545000000000000 : ℚ), (-15060668699621/69570000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
          pairSlope := ![(-20058581620149/856812500000000 : ℚ), (-2330801974763/173925000000000 : ℚ), (985934027223/390625000000 : ℚ)]
          pairLower := ![(-419/4448 : ℚ), (-47/698 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-65/2784 : ℚ), (-7/400 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10767071009/10000000000000 : ℚ),(1076707101/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135307134511/10000000000000 : ℚ),(8456695907/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8489907611/5000000000000 : ℚ),(16979815223/10000000000000 : ℚ)⟩, ⟨(3429450823/5000000000000 : ℚ),(6858901647/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(98219823/2500000000000 : ℚ),(392879293/10000000000000 : ℚ)⟩, ⟨(180385959/10000000000000 : ℚ),(4509649/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-132820300057/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (2622902950503/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-62226257952981/137090000000000000 : ℚ), (-13256550487669/69570000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
          pairSlope := ![(-3570467912307/171362500000000 : ℚ), (-1020119646221/86962500000000 : ℚ), (1002227208449/390625000000 : ℚ)]
          pairLower := ![(-419/4448 : ℚ), (-47/698 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-65/2784 : ℚ), (-7/400 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74118471/78125000000 : ℚ),(9487164289/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59611430693/5000000000000 : ℚ),(119222861387/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3017626033/2000000000000 : ℚ),(7544065083/5000000000000 : ℚ)⟩, ⟨(2996654691/5000000000000 : ℚ),(5993309383/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(65118043/2000000000000 : ℚ),(40698777/1250000000000 : ℚ)⟩, ⟨(36837881/2500000000000 : ℚ),(5894061/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-3301240437687/200000000000000 : ℚ), (-276483895129877/200000000000000 : ℚ), (-17/10 : ℚ), (-196719081749/40000000000000 : ℚ)]
          slope := ![(-29179250517807/200000000000000 : ℚ), (474075272569689/200000000000000 : ℚ), (27/10 : ℚ), (13613715733869/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2108205218120697/21574730000000000000 : ℚ), (22067931550867/483255000000000000 : ℚ), (-1150843259011/751953125000 : ℚ)]
          pairSlope := ![(-20980997325339/4213814453125000 : ℚ), (-633678090017/1208137500000000 : ℚ), (1902796384011/751953125000 : ℚ)]
          pairLower := ![(-18919/355840 : ℚ), (-305/11168 : ℚ), (947/1024 : ℚ)]
          pairUpper := ![(23/1392 : ℚ), (31/1400 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(2032969817131/2500000000000 : ℚ),(325275170741/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14464638363/5000000000000 : ℚ),(28929276727/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8779171714253/10000000000000 : ℚ),(4389585857127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252105846923/10000000000000 : ℚ),(63026461731/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1812204547/5000000000000 : ℚ),(724881819/2000000000000 : ℚ)⟩, ⟨(74987001/1250000000000 : ℚ),(599896009/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(340510789/10000000000000 : ℚ),(34051079/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1247533361099/80000000000000 : ℚ), (-113411168941627/80000000000000 : ℚ), (-7/4 : ℚ), (-14538290271/3200000000000 : ℚ)]
          slope := ![(-10910105418641/80000000000000 : ℚ), (192403555532529/80000000000000 : ℚ), (11/4 : ℚ), (4977294427369/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(904028267621271/10787365000000000000 : ℚ), (12235362821971/322170000000000000 : ℚ), (-1182430505759/751953125000 : ℚ)]
          pairSlope := ![(-7265478983247/1685525781250000 : ℚ), (-178842641551/402712500000000 : ℚ), (1934383630759/751953125000 : ℚ)]
          pairLower := ![(-18919/355840 : ℚ), (-305/11168 : ℚ), (947/1024 : ℚ)]
          pairUpper := ![(23/1392 : ℚ), (31/1400 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(8100797781543/10000000000000 : ℚ),(1012599722693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(207689861/80000000000 : ℚ),(12980616313/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8745616160569/10000000000000 : ℚ),(874561616057/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226240655789/10000000000000 : ℚ),(22624065579/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(782455037/2500000000000 : ℚ),(3129820149/10000000000000 : ℚ)⟩, ⟨(501062837/10000000000000 : ℚ),(250531419/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(140722183/5000000000000 : ℚ),(281444367/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-296363992639/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (6396542243109/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4871492064947/7720000000000000 : ℚ), (-12376139173471/38090000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
          pairSlope := ![(-6104195123211/241250000000000 : ℚ), (-18818836028769/1190312500000000 : ℚ), (985934027223/390625000000 : ℚ)]
          pairLower := ![(-1077/11168 : ℚ), (-1/14 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-305/11168 : ℚ), (-257/11216 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8716588017/10000000000000 : ℚ),(4358294009/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118454485983/10000000000000 : ℚ),(3701702687/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(18090426447/10000000000000 : ℚ),(1130651653/625000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(74987001/1250000000000 : ℚ),(599896009/10000000000000 : ℚ)⟩, ⟨(186735477/5000000000000 : ℚ),(74694191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-107106124703/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (2287251619147/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2184494705167/3860000000000000 : ℚ), (-5473832288163/19045000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
          pairSlope := ![(-2720946987743/120625000000000 : ℚ), (-33073745487587/2380625000000000 : ℚ), (1002227208449/390625000000 : ℚ)]
          pairLower := ![(-1077/11168 : ℚ), (-1/14 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-305/11168 : ℚ), (-257/11216 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7650437477/10000000000000 : ℚ),(3825218739/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3248936959/312500000000 : ℚ),(103965982689/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16093882251/10000000000000 : ℚ),(4023470563/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(501062837/10000000000000 : ℚ),(250531419/5000000000000 : ℚ)⟩, ⟨(38651967/1250000000000 : ℚ),(309215737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-761902522813/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (11591509543857/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(311896820383/20540000000000000 : ℚ), (55478173607/1351250000000000 : ℚ), (-4073557377264141/2794000000000000 : ℚ)]
            pairSlope := ![(-1407787025837/200585937500000 : ℚ), (-244629316621/168906250000000 : ℚ), (16726283177327/6821289062500 : ℚ)]
            pairLower := ![(-9885/178688 : ℚ), (-1/32 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(385/178688 : ℚ), (95/5608 : ℚ), (33595/34816 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(350139027/156250000000 : ℚ),(22408897729/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42931516829/2000000000000 : ℚ),(107328792073/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(806880959/2000000000000 : ℚ),(1008601199/2500000000000 : ℚ)⟩, ⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(315541/5000000000000 : ℚ),(631083/10000000000000 : ℚ)⟩, ⟨(33044723/2000000000000 : ℚ),(2581619/156250000000 : ℚ)⟩, ⟨(9081102626419/10000000000000 : ℚ),(454055131321/500000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-280209105089/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (4217961690811/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(269708542219/20540000000000000 : ℚ), (370274465507/10810000000000000 : ℚ), (-1900682428267311/1270000000000000 : ℚ)]
            pairSlope := ![(-1218123160109/200585937500000 : ℚ), (-207176271797/168906250000000 : ℚ), (1544358873897/620117187500 : ℚ)]
            pairLower := ![(-9885/178688 : ℚ), (-1/32 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(385/178688 : ℚ), (95/5608 : ℚ), (33595/34816 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5003734019/2500000000000 : ℚ),(20014936077/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(958627657/50000000000 : ℚ),(191725531401/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3490788493/10000000000000 : ℚ),(1745394247/5000000000000 : ℚ)⟩, ⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(116063/2500000000000 : ℚ),(464253/10000000000000 : ℚ)⟩, ⟨(67373313/5000000000000 : ℚ),(134746627/10000000000000 : ℚ)⟩, ⟨(9064907405291/10000000000000 : ℚ),(2266226851323/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-956898341097/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (2675975693517/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1156723188787/20541000000000000 : ℚ), (55478173607/1351250000000000 : ℚ), (-151750956019/93994140625 : ℚ)]
            pairSlope := ![(-96035720416/25074462890625 : ℚ), (-244629316621/168906250000000 : ℚ), (245745096644/93994140625 : ℚ)]
            pairLower := ![(-15997/357376 : ℚ), (-1/32 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(71/5584 : ℚ), (95/5608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14072034427/5000000000000 : ℚ),(5628813771/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247775527177/10000000000000 : ℚ),(123887763589/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2277537493/10000000000000 : ℚ),(1138768747/5000000000000 : ℚ)⟩, ⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(76145621/10000000000000 : ℚ),(38072811/5000000000000 : ℚ)⟩, ⟨(33044723/2000000000000 : ℚ),(2581619/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-353412042603/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (977861863693/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1967916946993/41082000000000000 : ℚ), (370274465507/10810000000000000 : ℚ), (-499412079/300781250 : ℚ)]
            pairSlope := ![(-65914913503/20059570312500 : ℚ), (-207176271797/168906250000000 : ℚ), (800193329/300781250 : ℚ)]
            pairLower := ![(-15997/357376 : ℚ), (-1/32 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(71/5584 : ℚ), (95/5608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25243717327/10000000000000 : ℚ),(1577732333/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222241332657/10000000000000 : ℚ),(111120666329/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(974947427/5000000000000 : ℚ),(389978971/2000000000000 : ℚ)⟩, ⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩]
            upperPowers := ![⟨(7651923/1250000000000 : ℚ),(12243077/2000000000000 : ℚ)⟩, ⟨(67373313/5000000000000 : ℚ),(134746627/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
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

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (7/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (7/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.cell
    { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-1947147352819/200000000000000 : ℚ)]
      slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (20927323981989/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(1013367585871/2518000000000000 : ℚ), (-64133697663/300625000000000 : ℚ), (-3504382101451787/2770000000000000 : ℚ)]
      pairSlope := ![(90548628819/12294921875000 : ℚ), (455105163667/18789062500000 : ℚ), (24300001315889/10820312500000 : ℚ)]
      pairLower := ![(-17/464 : ℚ), (1/112 : ℚ), (219/256 : ℚ)]
      pairUpper := ![(851/11136 : ℚ), (75/704 : ℚ), (781/832 : ℚ)]
      anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57269039787/10000000000000 : ℚ),(14317259947/2500000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(387543036703/10000000000000 : ℚ),(12110719897/312500000000 : ℚ)⟩]
      lowerPowers := ![⟨(41444181/312500000000 : ℚ),(1326213793/10000000000000 : ℚ)⟩, ⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩]
      upperPowers := ![⟨(1206565561/1250000000000 : ℚ),(9652524489/10000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(2107486586501/2500000000000 : ℚ),(1685989269201/2000000000000 : ℚ)⟩] }
    { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-728665043327/80000000000000 : ℚ)]
      slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (7748588844469/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(4419689001149/12590000000000000 : ℚ), (-459525347107/2405000000000000 : ℚ), (-717588997565117/554000000000000 : ℚ)]
      pairSlope := ![(160162647477/24589843750000 : ℚ), (1627829690333/75156250000000 : ℚ), (1230852443119/541015625000 : ℚ)]
      pairLower := ![(-17/464 : ℚ), (1/112 : ℚ), (219/256 : ℚ)]
      pairUpper := ![(851/11136 : ℚ), (75/704 : ℚ), (781/832 : ℚ)]
      anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52047503093/10000000000000 : ℚ),(26023751547/5000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352208583839/10000000000000 : ℚ),(2201303649/62500000000 : ℚ)⟩]
      lowerPowers := ![⟨(562056651/5000000000000 : ℚ),(1124113303/10000000000000 : ℚ)⟩, ⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩]
      upperPowers := ![⟨(4243956593/5000000000000 : ℚ),(8487913187/10000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(4201662844257/5000000000000 : ℚ),(1680665137703/2000000000000 : ℚ)⟩] }
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 1 (1/4 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 0 (125/128 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-512375366771/40000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (24873677794251/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1071537427403/5388750000000000 : ℚ), (-1182525781077/2763437500000000 : ℚ), (-132072641250771613/89370000000000000 : ℚ)]
          pairSlope := ![(39182714813/3367968750000 : ℚ), (45313536346969/1727148437500000 : ℚ), (107916091449647/43637695312500 : ℚ)]
          pairLower := ![(-11/692 : ℚ), (95/5608 : ℚ), (16187/17408 : ℚ)]
          pairUpper := ![(3607/44288 : ℚ), (75/704 : ℚ), (1613/1664 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75349318641/10000000000000 : ℚ),(37674659321/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57577957857/1250000000000 : ℚ),(460623662857/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(139146983/10000000000000 : ℚ),(17393373/1250000000000 : ℚ)⟩, ⟨(33044723/2000000000000 : ℚ),(2581619/156250000000 : ℚ)⟩, ⟨(2054315903033/2500000000000 : ℚ),(8217263612133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11463631033/10000000000000 : ℚ),(5731815517/5000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(4596939912173/5000000000000 : ℚ),(9193879824347/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-963593849803/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9256687011869/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1505466392359/8622000000000000 : ℚ), (-33969013872127/88430000000000000 : ℚ), (-135606295931333813/89370000000000000 : ℚ)]
          pairSlope := ![(1729919660357/168398437500000 : ℚ), (40538758856211/1727148437500000 : ℚ), (21926339026319/8727539062500 : ℚ)]
          pairLower := ![(-11/692 : ℚ), (95/5608 : ℚ), (16187/17408 : ℚ)]
          pairUpper := ![(3607/44288 : ℚ), (75/704 : ℚ), (1613/1664 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68828132127/10000000000000 : ℚ),(2150879129/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420758500539/10000000000000 : ℚ),(21037925027/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(28279917/2500000000000 : ℚ),(113119669/10000000000000 : ℚ)⟩, ⟨(67373313/5000000000000 : ℚ),(134746627/10000000000000 : ℚ)⟩, ⟨(409371965641/500000000000 : ℚ),(8187439312821/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10112655277/10000000000000 : ℚ),(5056327639/5000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(917958135021/1000000000000 : ℚ),(9179581350211/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-2936077186029/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (27103157247897/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1016101691917/10730000000000000 : ℚ), (-1182525781077/2763437500000000 : ℚ), (-482967064418/298095703125 : ℚ)]
          pairSlope := ![(1338702325463/83828125000000 : ℚ), (45313536346969/1727148437500000 : ℚ), (781062767543/298095703125 : ℚ)]
          pairLower := ![(-65/11072 : ℚ), (95/5608 : ℚ), (33595/34816 : ℚ)]
          pairUpper := ![(63/692 : ℚ), (75/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10794401419/1250000000000 : ℚ),(86355211353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100382063881/2000000000000 : ℚ),(250955159703/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4725259/5000000000000 : ℚ),(9450519/10000000000000 : ℚ)⟩, ⟨(33044723/2000000000000 : ℚ),(2581619/156250000000 : ℚ)⟩, ⟨(9081102626419/10000000000000 : ℚ),(454055131321/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(774288899/500000000000 : ℚ),(15485777981/10000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1107132777181/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10111880466347/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(180055776423/2146000000000000 : ℚ), (-33969013872127/88430000000000000 : ℚ), (-2483665011884/1490478515625 : ℚ)]
          pairSlope := ![(2375252061619/167656250000000 : ℚ), (40538758856211/1727148437500000 : ℚ), (3974143527509/1490478515625 : ℚ)]
          pairLower := ![(-65/11072 : ℚ), (95/5608 : ℚ), (33595/34816 : ℚ)]
          pairUpper := ![(63/692 : ℚ), (75/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39540456327/5000000000000 : ℚ),(15816182531/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28726933143/625000000000 : ℚ),(459630930289/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7309539/10000000000000 : ℚ),(365477/500000000000 : ℚ)⟩, ⟨(67373313/5000000000000 : ℚ),(134746627/10000000000000 : ℚ)⟩, ⟨(9064907405291/10000000000000 : ℚ),(2266226851323/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(6868545121/5000000000000 : ℚ),(13737090243/10000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2336625576943/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (23473306085679/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5807222797721/29165000000000000 : ℚ), (-76259589612637/292390000000000000 : ℚ), (-597720649037877/405200000000000 : ℚ)]
          pairSlope := ![(1249659649827/113925781250000 : ℚ), (25945950680793/1142148437500000 : ℚ), (977453024413/395703125000 : ℚ)]
          pairLower := ![(-31/1856 : ℚ), (11/936 : ℚ), (23787/25600 : ℚ)]
          pairUpper := ![(2825/35584 : ℚ), (283/2816 : ℚ), (31/32 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68724281673/10000000000000 : ℚ),(34362140837/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(217345426719/5000000000000 : ℚ),(434690853439/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31808709/2000000000000 : ℚ),(79521773/5000000000000 : ℚ)⟩, ⟨(15390597/2500000000000 : ℚ),(61562389/10000000000000 : ℚ)⟩, ⟨(8201045277161/10000000000000 : ℚ),(4100522638581/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10699462323/10000000000000 : ℚ),(2674865581/2500000000000 : ℚ)⟩, ⟨(20221586227/10000000000000 : ℚ),(5055396557/2500000000000 : ℚ)⟩, ⟨(4589249150787/5000000000000 : ℚ),(367139932063/400000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-877373938949/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8720666297959/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(43273434344813/247902500000000000 : ℚ), (-17042044905001/73097500000000000 : ℚ), (-15342304908197259/10130000000000000 : ℚ)]
          pairSlope := ![(7495142854143/774695312500000 : ℚ), (11568637135341/571074218750000 : ℚ), (992958698159/395703125000 : ℚ)]
          pairLower := ![(-31/1856 : ℚ), (11/936 : ℚ), (23787/25600 : ℚ)]
          pairUpper := ![(2825/35584 : ℚ), (283/2816 : ℚ), (31/32 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31334783533/5000000000000 : ℚ),(62669567067/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198196961317/5000000000000 : ℚ),(79278784527/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(129614991/10000000000000 : ℚ),(8100937/625000000000 : ℚ)⟩, ⟨(49297091/10000000000000 : ℚ),(12324273/2500000000000 : ℚ)⟩, ⟨(8170980893297/10000000000000 : ℚ),(4085490446649/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2356623189/2500000000000 : ℚ),(9426492757/10000000000000 : ℚ)⟩, ⟨(18026977177/10000000000000 : ℚ),(9013488589/5000000000000 : ℚ)⟩, ⟨(286373112233/312500000000 : ℚ),(9163939591457/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1988138109819/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (21203639788293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(51272146835833/1428870000000000000 : ℚ), (-75750515109531/646570000000000000 : ℚ), (-40959609217/25292968750 : ℚ)]
            pairSlope := ![(11441220261487/2232609375000000 : ℚ), (6625370508471/631416015625000 : ℚ), (66252577967/25292968750 : ℚ)]
            pairLower := ![(-25/3712 : ℚ), (11/936 : ℚ), (49387/51200 : ℚ)]
            pairUpper := ![(541/11120 : ℚ), (685/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58474650287/10000000000000 : ℚ),(3654665643/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392659996079/10000000000000 : ℚ),(4908249951/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13692933/10000000000000 : ℚ),(6846467/5000000000000 : ℚ)⟩, ⟨(15390597/2500000000000 : ℚ),(61562389/10000000000000 : ℚ)⟩, ⟨(9072463908461/10000000000000 : ℚ),(4536231954231/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(285200111/1000000000000 : ℚ),(2852001111/10000000000000 : ℚ)⟩, ⟨(5209480421/10000000000000 : ℚ),(2604740211/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-744291771367/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (7853927491641/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(43940353971061/1428870000000000000 : ℚ), (-16548235549631/161642500000000000 : ℚ), (-147443489366/88525390625 : ℚ)]
            pairSlope := ![(9840658526473/2232609375000000 : ℚ), (720658760679/78927001953125 : ℚ), (235968879991/88525390625 : ℚ)]
            pairLower := ![(-25/3712 : ℚ), (11/936 : ℚ), (49387/51200 : ℚ)]
            pairUpper := ![(541/11120 : ℚ), (685/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53163697953/10000000000000 : ℚ),(26581848977/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71399340833/2000000000000 : ℚ),(178498352083/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10663827/10000000000000 : ℚ),(2665957/2500000000000 : ℚ)⟩, ⟨(49297091/10000000000000 : ℚ),(12324273/2500000000000 : ℚ)⟩, ⟨(1811224896007/2000000000000 : ℚ),(2264031120009/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(245190881/1000000000000 : ℚ),(2451908811/10000000000000 : ℚ)⟩, ⟨(4528916427/10000000000000 : ℚ),(1132229107/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3526599573063/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (30418043543019/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2049556352494453/2825970000000000000 : ℚ), (-14579459195131/10024375000000000 : ℚ), (-551288310821/339746093750 : ℚ)]
            pairSlope := ![(54051946702741/2207789062500000 : ℚ), (5418426726999/156630859375000 : ℚ), (891034404571/339746093750 : ℚ)]
            pairLower := ![(253/7424 : ℚ), (97/1872 : ℚ), (98921/102400 : ℚ)]
            pairUpper := ![(247/2780 : ℚ), (283/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103723516853/10000000000000 : ℚ),(51861758427/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70412137831/1250000000000 : ℚ),(563297102649/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(218138791/2000000000000 : ℚ),(272673489/2500000000000 : ℚ)⟩, ⟨(3381099119/10000000000000 : ℚ),(42263739/125000000000 : ℚ)⟩, ⟨(2277241398857/2500000000000 : ℚ),(9108965595429/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7249880183/5000000000000 : ℚ),(14499760367/10000000000000 : ℚ)⟩, ⟨(20221586227/10000000000000 : ℚ),(5055396557/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1334326941679/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (11387206176599/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1836627711437257/2825970000000000000 : ℚ), (-211206283977877/160390000000000000 : ℚ), (-283508679009/169873046875 : ℚ)]
            pairSlope := ![(48072141073087/2207789062500000 : ℚ), (19447882262523/626523437500000 : ℚ), (453381725884/169873046875 : ℚ)]
            pairLower := ![(253/7424 : ℚ), (97/1872 : ℚ), (98921/102400 : ℚ)]
            pairUpper := ![(247/2780 : ℚ), (283/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95309067261/10000000000000 : ℚ),(47654533631/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(258800140377/5000000000000 : ℚ),(103520056151/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(921142953/10000000000000 : ℚ),(460571477/5000000000000 : ℚ)⟩, ⟨(728989387/2500000000000 : ℚ),(2915957549/10000000000000 : ℚ)⟩, ⟨(9093236548231/10000000000000 : ℚ),(1136654568529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1284675473/1000000000000 : ℚ),(12846754731/10000000000000 : ℚ)⟩, ⟨(18026977177/10000000000000 : ℚ),(9013488589/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (125/128 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2542681783383/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (24756171693921/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(870223460179209/5081060000000000000 : ℚ), (-3521730817213/12210000000000000 : ℚ), (-7897390059981833/5370000000000000 : ℚ)]
          pairSlope := ![(53830634604311/3969578125000000 : ℚ), (50461276518583/2167275000000000 : ℚ), (12929347559167/5244140625000 : ℚ)]
          pairLower := ![(-2159/177920 : ℚ), (71/5584 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(641/7424 : ℚ), (71/700 : ℚ), (12887/13312 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74784758333/10000000000000 : ℚ),(37392379167/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458447623961/10000000000000 : ℚ),(229223811981/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(33561801/5000000000000 : ℚ),(67123603/10000000000000 : ℚ)⟩, ⟨(76145621/10000000000000 : ℚ),(38072811/5000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13421287483/10000000000000 : ℚ),(3355321871/2500000000000 : ℚ)⟩, ⟨(10365800301/5000000000000 : ℚ),(20731600603/10000000000000 : ℚ)⟩, ⟨(9161213467299/10000000000000 : ℚ),(91612134673/100000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-956240863519/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9211674329121/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(23982525854833/158783125000000000 : ℚ), (-630064532293/2442000000000000 : ℚ), (-2702653813988869/1790000000000000 : ℚ)]
          pairSlope := ![(1488999250953/124049316406250 : ℚ), (22510965192919/1083637500000000 : ℚ), (4377906886587/1748046875000 : ℚ)]
          pairLower := ![(-2159/177920 : ℚ), (71/5584 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(641/7424 : ℚ), (71/700 : ℚ), (12887/13312 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68302918821/10000000000000 : ℚ),(34151459411/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83742493901/2000000000000 : ℚ),(209356234753/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(53836479/10000000000000 : ℚ),(168239/31250000000 : ℚ)⟩, ⟨(7651923/1250000000000 : ℚ),(12243077/2000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2374844499/2000000000000 : ℚ),(371069453/312500000000 : ℚ)⟩, ⟨(369803353/200000000000 : ℚ),(18490167651/10000000000000 : ℚ)⟩, ⟨(1829272579767/2000000000000 : ℚ),(2286590724709/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-2929094061587/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (5412510462879/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(205431811876601/6074290000000000000 : ℚ), (-3521730817213/12210000000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
          pairSlope := ![(217711375436031/11863847656250000 : ℚ), (50461276518583/2167275000000000 : ℚ), (118234522837/45166015625 : ℚ)]
          pairLower := ![(-131/71168 : ℚ), (71/5584 : ℚ), (987/1024 : ℚ)]
          pairUpper := ![(67/696 : ℚ), (71/700 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86149825339/10000000000000 : ℚ),(4307491267/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1957649907/39062500000 : ℚ),(501158376193/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(412537/10000000000000 : ℚ),(206269/5000000000000 : ℚ)⟩, ⟨(76145621/10000000000000 : ℚ),(38072811/5000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(10365800301/5000000000000 : ℚ),(20731600603/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1104450884583/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10096286004211/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(730815326677/24297160000000000 : ℚ), (-630064532293/2442000000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
          pairSlope := ![(48416812534287/2965961914062500 : ℚ), (22510965192919/1083637500000000 : ℚ), (962521251179/361328125000 : ℚ)]
          pairLower := ![(-131/71168 : ℚ), (71/5584 : ℚ), (987/1024 : ℚ)]
          pairUpper := ![(67/696 : ℚ), (71/700 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78889348897/10000000000000 : ℚ),(39444674449/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4589220911/100000000000 : ℚ),(458922091101/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(301101/10000000000000 : ℚ),(150551/5000000000000 : ℚ)⟩, ⟨(7651923/1250000000000 : ℚ),(12243077/2000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(369803353/200000000000 : ℚ),(18490167651/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2323678740029/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (23391331261857/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(16102252204693/86900000000000000 : ℚ), (-12534133291763/68870000000000000 : ℚ), (-602712571370819/410000000000000 : ℚ)]
          pairSlope := ![(4183048533533/339453125000000 : ℚ), (89152249683973/4304375000000000 : ℚ), (493444816031/200195312500 : ℚ)]
          pairLower := ![(-1269/89344 : ℚ), (1/112 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(7421/89344 : ℚ), (271/2804 : ℚ), (991/1024 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266966767/39062500000 : ℚ),(68343492353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86634560229/2000000000000 : ℚ),(216586400573/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(102676207/10000000000000 : ℚ),(6417263/625000000000 : ℚ)⟩, ⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(755530539/625000000000 : ℚ),(96707909/80000000000 : ℚ)⟩, ⟨(9098849143/5000000000000 : ℚ),(18197698287/10000000000000 : ℚ)⟩, ⟨(4576768951251/5000000000000 : ℚ),(9153537902503/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-872422791181/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8689317369843/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(14161722602847/86900000000000000 : ℚ), (-5587125012547/34435000000000000 : ℚ), (-618778026871001/410000000000000 : ℚ)]
          pairSlope := ![(3696383977947/339453125000000 : ℚ), (4958502758111/269023437500000 : ℚ), (125310154123/50048828125 : ℚ)]
          pairLower := ![(-1269/89344 : ℚ), (1/112 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(7421/89344 : ℚ), (271/2804 : ℚ), (991/1024 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31157956827/5000000000000 : ℚ),(12463182731/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98742242839/2500000000000 : ℚ),(394968971357/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16600441/2000000000000 : ℚ),(41501103/5000000000000 : ℚ)⟩, ⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2668590077/2500000000000 : ℚ),(10674360309/10000000000000 : ℚ)⟩, ⟨(16191087669/10000000000000 : ℚ),(1619108767/1000000000000 : ℚ)⟩, ⟨(4569278963611/5000000000000 : ℚ),(9138557927223/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1984152973797/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (21176869472163/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(520785459631/20298000000000000 : ℚ), (-2905488499189/37580000000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
            pairSlope := ![(1236448642663/198222656250000 : ℚ), (21109617975411/2348750000000000 : ℚ), (118234522837/45166015625 : ℚ)]
            pairLower := ![(-725/178688 : ℚ), (1/112 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(589/11168 : ℚ), (637/11216 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14589360101/2500000000000 : ℚ),(11671488081/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98041062371/2500000000000 : ℚ),(78432849897/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3485419/10000000000000 : ℚ),(174271/500000000000 : ℚ)⟩, ⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1773159103/5000000000000 : ℚ),(3546318207/10000000000000 : ℚ)⟩, ⟨(108281403/250000000000 : ℚ),(4331256121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-742772271441/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (1568744037619/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(93511439047/4228750000000000 : ℚ), (-631825723937/9395000000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
            pairSlope := ![(22237873764/4129638671875 : ℚ), (2287530455581/293593750000000 : ℚ), (962521251179/361328125000 : ℚ)]
            pairLower := ![(-725/178688 : ℚ), (1/112 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(589/11168 : ℚ), (637/11216 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13263790561/2500000000000 : ℚ),(10611032449/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178266367911/5000000000000 : ℚ),(356532735823/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2646471/10000000000000 : ℚ),(330809/1250000000000 : ℚ)⟩, ⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3061150599/10000000000000 : ℚ),(15305753/50000000000 : ℚ)⟩, ⟨(750514233/2000000000000 : ℚ),(1876285583/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3521118413479/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (30388268129589/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4838859783659/5730000000000000 : ℚ), (-95936256322217/74650000000000000 : ℚ), (-140499076361/86669921875 : ℚ)]
            pairSlope := ![(522224701301/19584960937500 : ℚ), (37472148039277/1166406250000000 : ℚ), (227168998236/86669921875 : ℚ)]
            pairLower := ![(13097/357376 : ℚ), (11/224 : ℚ), (1977/2048 : ℚ)]
            pairUpper := ![(259/2792 : ℚ), (271/2804 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103562306277/10000000000000 : ℚ),(51781153139/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562745706103/10000000000000 : ℚ),(70343213263/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(663583231/5000000000000 : ℚ),(1327166463/10000000000000 : ℚ)⟩, ⟨(91398827/312500000000 : ℚ),(584952493/2000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(2036328119/1250000000000 : ℚ),(16290624953/10000000000000 : ℚ)⟩, ⟨(9098849143/5000000000000 : ℚ),(18197698287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1332214711573/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (2275146373313/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7245201390913/9550000000000000 : ℚ), (-8667218220393/7465000000000000 : ℚ), (-578020699841/346679687500 : ℚ)]
            pairSlope := ![(1551849678367/65283203125000 : ℚ), (1677636010309/58320312500000 : ℚ), (924700387341/346679687500 : ℚ)]
            pairLower := ![(13097/357376 : ℚ), (11/224 : ℚ), (1977/2048 : ℚ)]
            pairUpper := ![(259/2792 : ℚ), (271/2804 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47579096841/5000000000000 : ℚ),(95158193683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517078721207/10000000000000 : ℚ),(64634840151/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(224987151/2000000000000 : ℚ),(281233939/2500000000000 : ℚ)⟩, ⟨(2515636189/10000000000000 : ℚ),(251563619/1000000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3616154451/2500000000000 : ℚ),(2892923561/2000000000000 : ℚ)⟩, ⟨(16191087669/10000000000000 : ℚ),(1619108767/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (7/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (7/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-301587846717/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (6467302180017/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(11117196744429/95230000000000000 : ℚ), (247966811013/1310000000000000 : ℚ), (-7662251261108851/6390000000000000 : ℚ)]
        pairSlope := ![(-459413148733/18599609375000 : ℚ), (-430709520093/40937500000000 : ℚ), (13558673164127/6240234375000 : ℚ)]
        pairLower := ![(-13/112 : ℚ), (-9/116 : ℚ), (173/208 : ℚ)]
        pairUpper := ![(53/11264 : ℚ), (23/1392 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34649339/39062500000 : ℚ),(1774046157/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23952971037/2000000000000 : ℚ),(59882427593/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(14918611151/5000000000000 : ℚ),(29837222303/10000000000000 : ℚ)⟩, ⟨(5027918263/5000000000000 : ℚ),(10055836527/10000000000000 : ℚ)⟩, ⟨(3040349276441/5000000000000 : ℚ),(6080698552883/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5199657/10000000000000 : ℚ),(2599829/5000000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-109029301917/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (2313302093113/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(4987996873823/47615000000000000 : ℚ), (217121574187/1310000000000000 : ℚ), (-7837325831836579/6390000000000000 : ℚ)]
        pairSlope := ![(-2062627964859/92998046875000 : ℚ), (-758940274497/81875000000000 : ℚ), (6861199389187/3120117187500 : ℚ)]
        pairLower := ![(-13/112 : ℚ), (-9/116 : ℚ), (173/208 : ℚ)]
        pairUpper := ![(53/11264 : ℚ), (23/1392 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3893903639/5000000000000 : ℚ),(7787807279/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105150095141/10000000000000 : ℚ),(52575047571/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(26791353609/10000000000000 : ℚ),(2679135361/1000000000000 : ℚ)⟩, ⟨(2212317421/2500000000000 : ℚ),(1769853937/2000000000000 : ℚ)⟩, ⟨(3012469210321/5000000000000 : ℚ),(6024938420643/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1988721/5000000000000 : ℚ),(3977443/10000000000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-1892142816329/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (20553132247911/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(9911809082373/23215000000000000 : ℚ), (-161525724137/2590000000000000 : ℚ), (-22906028263997/18562500000000 : ℚ)]
        pairSlope := ![(930375248957/90683593750000 : ℚ), (783070290519/40468750000000 : ℚ), (25657081564699/11601562500000 : ℚ)]
        pairLower := ![(-29/896 : ℚ), (3/928 : ℚ), (1405/1664 : ℚ)]
        pairUpper := ![(481/5632 : ℚ), (67/696 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27825629651/5000000000000 : ℚ),(55651259303/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190306780073/5000000000000 : ℚ),(380613560147/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(948949209/10000000000000 : ℚ),(94894921/1000000000000 : ℚ)⟩, ⟨(188733/1000000000000 : ℚ),(1887331/10000000000000 : ℚ)⟩, ⟨(6333038178629/10000000000000 : ℚ),(633303817863/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(260634893/200000000000 : ℚ),(13031744651/10000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-707705496873/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (304240107589/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(17395200974567/46430000000000000 : ℚ), (-14375639543/259000000000000 : ℚ), (-3750657617070703/2970000000000000 : ℚ)]
        pairSlope := ![(825742284829/90683593750000 : ℚ), (1393192498473/80937500000000 : ℚ), (6495056491937/2900390625000 : ℚ)]
        pairLower := ![(-29/896 : ℚ), (3/928 : ℚ), (1405/1664 : ℚ)]
        pairUpper := ![(481/5632 : ℚ), (67/696 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6318799079/1250000000000 : ℚ),(50550392633/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(345727394987/10000000000000 : ℚ),(86431848747/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(99921163/1250000000000 : ℚ),(159873861/2000000000000 : ℚ)⟩, ⟨(708429/5000000000000 : ℚ),(1416859/10000000000000 : ℚ)⟩, ⟨(78496134251/125000000000 : ℚ),(6279690740081/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(11523295081/10000000000000 : ℚ),(5761647541/5000000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-5/32 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 0 (125/128 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (125/128 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-540218352237/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (9335065200309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5331852284149/31633650000000000 : ℚ), (28368386164947/171170000000000000 : ℚ), (-8645104447842713/5990000000000000 : ℚ)]
          pairSlope := ![(-18367801777829/1235689453125000 : ℚ), (-48652580951583/5349062500000000 : ℚ), (14253824330707/5849609375000 : ℚ)]
          pairLower := ![(-1007/11168 : ℚ), (-10/139 : ℚ), (1529/1664 : ℚ)]
          pairUpper := ![(197/17920 : ℚ), (23/1392 : ℚ), (987/1024 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1986096883/1250000000000 : ℚ),(3177755013/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172871577783/10000000000000 : ℚ),(21608947223/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15088496839/10000000000000 : ℚ),(377212421/250000000000 : ℚ)⟩, ⟨(820087211/1000000000000 : ℚ),(8200872111/10000000000000 : ℚ)⟩, ⟨(994709473983/1250000000000 : ℚ),(1591535158373/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(51409833/10000000000000 : ℚ),(25704917/5000000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-197418020797/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (3375317395549/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(942931188745907/6326730000000000000 : ℚ), (12368391599941/85585000000000000 : ℚ), (-443627330858641/299500000000000 : ℚ)]
          pairSlope := ![(-6516556191173/494275781250000 : ℚ), (-21355806920829/2674531250000000 : ℚ), (14474160473877/5849609375000 : ℚ)]
          pairLower := ![(-1007/11168 : ℚ), (-10/139 : ℚ), (1529/1664 : ℚ)]
          pairUpper := ![(197/17920 : ℚ), (23/1392 : ℚ), (987/1024 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7050643599/5000000000000 : ℚ),(14101287199/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153423517979/10000000000000 : ℚ),(7671175899/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6689115329/5000000000000 : ℚ),(13378230659/10000000000000 : ℚ)⟩, ⟨(1437935133/2000000000000 : ℚ),(3594837833/5000000000000 : ℚ)⟩, ⟨(7924081789291/10000000000000 : ℚ),(1981020447323/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(41030103/10000000000000 : ℚ),(5128763/1250000000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/64 : ℚ)
        (.cell
          { offset := ![(-1234572471923/40000000000000 : ℚ), (-305949118125173/200000000000000 : ℚ), (-17/10 : ℚ), (-427204637343/200000000000000 : ℚ)]
            slope := ![(-43272641611809/200000000000000 : ℚ), (505286872925301/200000000000000 : ℚ), (27/10 : ℚ), (8052617714121/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3932088356999/14251250000000000 : ℚ), (-12631424001153/37610000000000000 : ℚ), (-706547208959/439453125000 : ℚ)]
            pairSlope := ![(-149612889223/8907031250000 : ℚ), (-47211028574037/2938281250000000 : ℚ), (1146000333959/439453125000 : ℚ)]
            pairLower := ![(-1759/22336 : ℚ), (-10/139 : ℚ), (3193/3328 : ℚ)]
            pairUpper := ![(-7/400 : ℚ), (-65/2784 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(2249625868567/2500000000000 : ℚ),(8998503474269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12564842273/10000000000000 : ℚ),(6282421137/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(9357164313431/10000000000000 : ℚ),(1169645539179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149122550261/10000000000000 : ℚ),(74561275131/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10468951407/10000000000000 : ℚ),(654309463/625000000000 : ℚ)⟩, ⟨(820087211/1000000000000 : ℚ),(8200872111/10000000000000 : ℚ)⟩, ⟨(8942153537883/10000000000000 : ℚ),(2235538384471/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(180385959/10000000000000 : ℚ),(4509649/250000000000 : ℚ)⟩, ⟨(98219823/2500000000000 : ℚ),(392879293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2359908222011/80000000000000 : ℚ), (-125733100753299/80000000000000 : ℚ), (-7/4 : ℚ), (-155441064923/80000000000000 : ℚ)]
            slope := ![(-3273646085281/16000000000000 : ℚ), (41091144144919/16000000000000 : ℚ), (11/4 : ℚ), (2898989811663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27871667991319/114010000000000000 : ℚ), (-5589428802887/18805000000000000 : ℚ), (-726584376083/439453125000 : ℚ)]
            pairSlope := ![(-1055415097423/71256250000000 : ℚ), (-1660147706937/117531250000000 : ℚ), (1166037501083/439453125000 : ℚ)]
            pairLower := ![(-1759/22336 : ℚ), (-10/139 : ℚ), (3193/3328 : ℚ)]
            pairUpper := ![(-7/400 : ℚ), (-65/2784 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(8980935768091/10000000000000 : ℚ),(2245233942023/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11102933207/10000000000000 : ℚ),(1387866651/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(2334724099143/2500000000000 : ℚ),(9338896396573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65886132083/5000000000000 : ℚ),(131772264167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1843937521/2000000000000 : ℚ),(4609843803/5000000000000 : ℚ)⟩, ⟨(1437935133/2000000000000 : ℚ),(3594837833/5000000000000 : ℚ)⟩, ⟨(8923657691307/10000000000000 : ℚ),(2230914422827/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(36837881/2500000000000 : ℚ),(5894061/400000000000 : ℚ)⟩, ⟨(65118043/2000000000000 : ℚ),(40698777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-1091353953997/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (14534627637051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1442848908661163/18900285000000000000 : ℚ), (9569598793767/233480000000000000 : ℚ), (-90866771362/56396484375 : ℚ)]
            pairSlope := ![(-705004621601/369146191406250 : ℚ), (-4511195200887/2918500000000000 : ℚ), (147263255737/56396484375 : ℚ)]
            pairLower := ![(-13687/357376 : ℚ), (-353/11120 : ℚ), (51169/53248 : ℚ)]
            pairUpper := ![(31/1400 : ℚ), (23/1392 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4012330713/1250000000000 : ℚ),(6419729141/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16822485691/625000000000 : ℚ),(269159771057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1494836817/10000000000000 : ℚ),(747418409/5000000000000 : ℚ)⟩, ⟨(450275983/5000000000000 : ℚ),(900551967/10000000000000 : ℚ)⟩, ⟨(8980485152589/10000000000000 : ℚ),(898048515259/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(340510789/10000000000000 : ℚ),(34051079/1000000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-404053220659/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (212969126843/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2432653551468599/37800570000000000000 : ℚ), (15978488268479/466960000000000000 : ℚ), (-4205128579787/2537841796875 : ℚ)]
            pairSlope := ![(-482935716389/295316953125000 : ℚ), (-7643350260291/5837000000000000 : ℚ), (6742970376662/2537841796875 : ℚ)]
            pairLower := ![(-13687/357376 : ℚ), (-353/11120 : ℚ), (51169/53248 : ℚ)]
            pairUpper := ![(31/1400 : ℚ), (23/1392 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28860944331/10000000000000 : ℚ),(7215236083/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60502592853/2500000000000 : ℚ),(242010371413/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1269851481/10000000000000 : ℚ),(634925741/5000000000000 : ℚ)⟩, ⟨(37893287/500000000000 : ℚ),(757865741/10000000000000 : ℚ)⟩, ⟨(8962619942051/10000000000000 : ℚ),(2240654985513/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(140722183/5000000000000 : ℚ),(281444367/10000000000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-532422881367/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (9250021484181/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3615169597737077/16166970000000000000 : ℚ), (2357928159/18906250000000 : ℚ), (-60963547040807171/42490000000000000 : ℚ)]
          pairSlope := ![(-50906227981873/3947014160156250 : ℚ), (-1671422447217/151250000000000 : ℚ), (5036967018707/2074707031250 : ℚ)]
          pairLower := ![(-1933/22432 : ℚ), (-53/692 : ℚ), (381/416 : ℚ)]
          pairUpper := ![(365/22528 : ℚ), (15/1384 : ℚ), (33521/34816 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15659496509/10000000000000 : ℚ),(1565949651/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171296694151/10000000000000 : ℚ),(21412086769/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3337508839/2500000000000 : ℚ),(13350035357/10000000000000 : ℚ)⟩, ⟨(9710875649/10000000000000 : ℚ),(194217513/200000000000 : ℚ)⟩, ⟨(394380511533/500000000000 : ℚ),(7887610230661/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(14650067/1000000000000 : ℚ),(146500671/10000000000000 : ℚ)⟩, ⟨(2473711/500000000000 : ℚ),(49474221/10000000000000 : ℚ)⟩, ⟨(902719552901/1000000000000 : ℚ),(9027195529011/10000000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-194516869117/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (26749341179/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(265333117739273/1347247500000000000 : ℚ), (66142562781/605000000000000 : ℚ), (-156401676430994667/106225000000000000 : ℚ)]
          pairSlope := ![(-30049273102739/2631342773437500 : ℚ), (-91914034481/9453125000000 : ℚ), (255714054948573/103735351562500 : ℚ)]
          pairLower := ![(-1933/22432 : ℚ), (-53/692 : ℚ), (381/416 : ℚ)]
          pairUpper := ![(365/22528 : ℚ), (15/1384 : ℚ), (33521/34816 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6947031039/5000000000000 : ℚ),(13894062079/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75992446531/5000000000000 : ℚ),(151984893063/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11810019339/10000000000000 : ℚ),(590500967/500000000000 : ℚ)⟩, ⟨(8540177193/10000000000000 : ℚ),(4270088597/5000000000000 : ℚ)⟩, ⟨(7853025793073/10000000000000 : ℚ),(3926512896537/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(29802873/2500000000000 : ℚ),(119211493/10000000000000 : ℚ)⟩, ⟨(39457241/10000000000000 : ℚ),(19728621/5000000000000 : ℚ)⟩, ⟨(4505051482393/5000000000000 : ℚ),(9010102964787/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/64 : ℚ)
        (.cell
          { offset := ![(-1234572471923/40000000000000 : ℚ), (-305949118125173/200000000000000 : ℚ), (-17/10 : ℚ), (-16996515167/8000000000000 : ℚ)]
            slope := ![(-43272641611809/200000000000000 : ℚ), (505286872925301/200000000000000 : ℚ), (27/10 : ℚ), (8025391493487/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18114907939483/112610000000000000 : ℚ), (-316666081857/655000000000000 : ℚ), (-548381026769/341796875000 : ℚ)]
            pairSlope := ![(-313380954337/21994140625000 : ℚ), (-777462356553/40937500000000 : ℚ), (890177901769/341796875000 : ℚ)]
            pairLower := ![(-3341/44864 : ℚ), (-53/692 : ℚ), (797/832 : ℚ)]
            pairUpper := ![(-3/256 : ℚ), (-81/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(2249625868567/2500000000000 : ℚ),(8998503474269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12497437621/10000000000000 : ℚ),(6248718811/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(9357164313431/10000000000000 : ℚ),(1169645539179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14861836099/1000000000000 : ℚ),(148618360991/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1125257507/1250000000000 : ℚ),(9002060057/10000000000000 : ℚ)⟩, ⟨(9710875649/10000000000000 : ℚ),(194217513/200000000000 : ℚ)⟩, ⟨(8904396428591/10000000000000 : ℚ),(556524776787/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(722871527/10000000000000 : ℚ),(90358941/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2359908222011/80000000000000 : ℚ), (-125733100753299/80000000000000 : ℚ), (-7/4 : ℚ), (-154591794669/80000000000000 : ℚ)]
            slope := ![(-3273646085281/16000000000000 : ℚ), (41091144144919/16000000000000 : ℚ), (11/4 : ℚ), (2888900431747/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15972034038391/112610000000000000 : ℚ), (-56331061719/131000000000000 : ℚ), (-4511289261277/2734375000000 : ℚ)]
            pairSlope := ![(-5507614128489/439882812500000 : ℚ), (-1372635719441/81875000000000 : ℚ), (7245664261277/2734375000000 : ℚ)]
            pairLower := ![(-3341/44864 : ℚ), (-53/692 : ℚ), (797/832 : ℚ)]
            pairUpper := ![(-3/256 : ℚ), (-81/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(8980935768091/10000000000000 : ℚ),(2245233942023/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5521135523/5000000000000 : ℚ),(11042271047/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(2334724099143/2500000000000 : ℚ),(9338896396573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32828413997/2500000000000 : ℚ),(131313655989/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(494106819/625000000000 : ℚ),(1581141821/2000000000000 : ℚ)⟩, ⟨(8540177193/10000000000000 : ℚ),(4270088597/5000000000000 : ℚ)⟩, ⟨(8885282421341/10000000000000 : ℚ),(4442641210671/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(151466669/2500000000000 : ℚ),(605866677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-1087373354323/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (2900245231917/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(408595375631517/4885750000000000000 : ℚ), (174101761581/5210000000000000 : ℚ), (-8463755677917/5263671875000 : ℚ)]
            pairSlope := ![(-458780804097/596405029296875 : ℚ), (-213836206601/81406250000000 : ℚ), (13727427552917/5263671875000 : ℚ)]
            pairLower := ![(-24533/717824 : ℚ), (-401/11072 : ℚ), (12773/13312 : ℚ)]
            pairUpper := ![(39/1408 : ℚ), (15/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31981569243/10000000000000 : ℚ),(7995392311/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268541225177/10000000000000 : ℚ),(134270612589/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(549601933/5000000000000 : ℚ),(1099203867/10000000000000 : ℚ)⟩, ⟨(1285521657/10000000000000 : ℚ),(642760829/5000000000000 : ℚ)⟩, ⟨(894404403439/1000000000000 : ℚ),(8944044034391/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12464569/200000000000 : ℚ),(623228451/10000000000000 : ℚ)⟩, ⟨(2473711/500000000000 : ℚ),(49474221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-402552237931/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (1062326664993/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(68728590060423/977150000000000000 : ℚ), (73250790801/2605000000000000 : ℚ), (-4351899144993/2631835937500 : ℚ)]
            pairSlope := ![(-628514965969/954248046875000 : ℚ), (-181569783533/81406250000000 : ℚ), (6983735082493/2631835937500 : ℚ)]
            pairLower := ![(-24533/717824 : ℚ), (-401/11072 : ℚ), (12773/13312 : ℚ)]
            pairUpper := ![(39/1408 : ℚ), (15/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28753731279/10000000000000 : ℚ),(359421641/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241437878407/10000000000000 : ℚ),(30179734801/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(928463599/10000000000000 : ℚ),(2321159/25000000000 : ℚ)⟩, ⟨(544496781/5000000000000 : ℚ),(1088993563/10000000000000 : ℚ)⟩, ⟨(8925579218077/10000000000000 : ℚ),(4462789609039/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(130229801/2500000000000 : ℚ),(104183841/2000000000000 : ℚ)⟩, ⟨(39457241/10000000000000 : ℚ),(19728621/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-293766158753/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (6361181318619/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7830191329361/15890000000000000 : ℚ), (-2249408574807/5270000000000000 : ℚ), (-5191602465829/3417968750000 : ℚ)]
          pairSlope := ![(-2872066785251/124140625000000 : ℚ), (-293566644679/16468750000000 : ℚ), (8609571215829/3417968750000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (-26/349 : ℚ), (2001/2176 : ℚ)]
          pairUpper := ![(-257/11216 : ℚ), (-305/11168 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4320090569/5000000000000 : ℚ),(8640181139/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3681239189/312500000000 : ℚ),(117799654049/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(4505773859/5000000000000 : ℚ),(9011547719/10000000000000 : ℚ)⟩, ⟨(7974218537451/10000000000000 : ℚ),(1993554634363/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(186735477/5000000000000 : ℚ),(74694191/2000000000000 : ℚ)⟩, ⟨(74987001/1250000000000 : ℚ),(599896009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-106149957533/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (90969462529/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7003643015329/15890000000000000 : ℚ), (-1996945394169/5270000000000000 : ℚ), (-21333503727057/13671875000000 : ℚ)]
          pairSlope := ![(-10221762182523/496562500000000 : ℚ), (-2587183353831/164687500000000 : ℚ), (35005378727057/13671875000000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (-26/349 : ℚ), (2001/2176 : ℚ)]
          pairUpper := ![(-257/11216 : ℚ), (-305/11168 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3791069911/5000000000000 : ℚ),(7582139823/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103374389237/10000000000000 : ℚ),(51687194619/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(989274457/1250000000000 : ℚ),(7914195657/10000000000000 : ℚ)⟩, ⟨(3970430037439/5000000000000 : ℚ),(7940860074879/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(38651967/1250000000000 : ℚ),(309215737/10000000000000 : ℚ)⟩, ⟨(501062837/10000000000000 : ℚ),(250531419/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-755111201347/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (11526346817217/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1995422198919/52805000000000000 : ℚ), (46379927817/1310000000000000 : ℚ), (-7255567591073/5000000000000 : ℚ)]
            pairSlope := ![(-1238929365373/206269531250000 : ℚ), (-35789558073/16375000000000 : ℚ), (477512847/195312500 : ℚ)]
            pairLower := ![(-27/512 : ℚ), (-191/5584 : ℚ), (32121/34816 : ℚ)]
            pairUpper := ![(2195/358912 : ℚ), (71/5584 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22209152979/10000000000000 : ℚ),(1110457649/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42690173397/2000000000000 : ℚ),(106725433493/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(886325567/2500000000000 : ℚ),(3545302269/10000000000000 : ℚ)⟩, ⟨(1101634391/10000000000000 : ℚ),(137704299/1250000000000 : ℚ)⟩, ⟨(2011256703907/2500000000000 : ℚ),(8045026815629/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5276861/5000000000000 : ℚ),(10553723/10000000000000 : ℚ)⟩, ⟨(76145621/10000000000000 : ℚ),(38072811/5000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-277665380437/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (4193554654949/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3436039437239/105610000000000000 : ℚ), (15552303737/524000000000000 : ℚ), (-7134403884284669/4790000000000000 : ℚ)]
            pairSlope := ![(-213950660089/41253906250000 : ℚ), (-60679880697/32750000000000 : ℚ), (1451792832443/584716796875 : ℚ)]
            pairLower := ![(-27/512 : ℚ), (-191/5584 : ℚ), (32121/34816 : ℚ)]
            pairUpper := ![(2195/358912 : ℚ), (71/5584 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9916620729/5000000000000 : ℚ),(19833241459/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190616120679/10000000000000 : ℚ),(4765403017/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3060257413/10000000000000 : ℚ),(1530128707/5000000000000 : ℚ)⟩, ⟨(930554649/10000000000000 : ℚ),(18611093/200000000000 : ℚ)⟩, ⟨(500792738017/625000000000 : ℚ),(8012683808273/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8179523/10000000000000 : ℚ),(2044881/2500000000000 : ℚ)⟩, ⟨(7651923/1250000000000 : ℚ),(12243077/2000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-954280196461/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (13356817080489/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(441991416017/6609843750000000 : ℚ), (46379927817/1310000000000000 : ℚ), (-5303083770064/3289794921875 : ℚ)]
            pairSlope := ![(-613893716867/206557617187500 : ℚ), (-35789558073/16375000000000 : ℚ), (8592878691939/3289794921875 : ℚ)]
            pairLower := ![(-43/1024 : ℚ), (-191/5584 : ℚ), (66937/69632 : ℚ)]
            pairUpper := ![(95/5608 : ℚ), (71/5584 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140335323/50000000000 : ℚ),(28067064601/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247348464453/10000000000000 : ℚ),(123674232227/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1916703549/10000000000000 : ℚ),(38334071/200000000000 : ℚ)⟩, ⟨(1101634391/10000000000000 : ℚ),(137704299/1250000000000 : ℚ)⟩, ⟨(1797814619013/2000000000000 : ℚ),(4494536547533/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33044723/2000000000000 : ℚ),(2581619/156250000000 : ℚ)⟩, ⟨(76145621/10000000000000 : ℚ),(38072811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-352427199387/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4880634530189/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(23952224682301/423030000000000000 : ℚ), (15552303737/524000000000000 : ℚ), (-2181493401161/1315917968750 : ℚ)]
            pairSlope := ![(-1052193973877/413115234375000 : ℚ), (-60679880697/32750000000000 : ℚ), (3497411369911/1315917968750 : ℚ)]
            pairLower := ![(-43/1024 : ℚ), (-191/5584 : ℚ), (66937/69632 : ℚ)]
            pairUpper := ![(95/5608 : ℚ), (71/5584 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25173371383/10000000000000 : ℚ),(3146671423/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221847024099/10000000000000 : ℚ),(2218470241/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1635736603/10000000000000 : ℚ),(408934151/2500000000000 : ℚ)⟩, ⟨(930554649/10000000000000 : ℚ),(18611093/200000000000 : ℚ)⟩, ⟨(2242837399271/2500000000000 : ℚ),(1794269919417/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67373313/5000000000000 : ℚ),(134746627/10000000000000 : ℚ)⟩, ⟨(7651923/1250000000000 : ℚ),(12243077/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-89996450809/40000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (8320341784977/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(420065943086511/2665352500000000000 : ℚ), (14022492894141/138730000000000000 : ℚ), (-19141289296955909/13307000000000000 : ℚ)]
          pairSlope := ![(-3980236825422/260288330078125 : ℚ), (-40433129890033/3468250000000000 : ℚ), (1263976549291/519804687500 : ℚ)]
          pairLower := ![(-341/3744 : ℚ), (-9/116 : ℚ), (499/544 : ℚ)]
          pairUpper := ![(905/90112 : ℚ), (47/5560 : ℚ), (49313/51200 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(827173261/625000000000 : ℚ),(13234772177/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6163216137/400000000000 : ℚ),(77040201713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15503510763/10000000000000 : ℚ),(3875877691/2500000000000 : ℚ)⟩, ⟨(5027918263/5000000000000 : ℚ),(10055836527/10000000000000 : ℚ)⟩, ⟨(7920533661129/10000000000000 : ℚ),(792053366113/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(40275233/10000000000000 : ℚ),(20137617/5000000000000 : ℚ)⟩, ⟨(25290783/10000000000000 : ℚ),(790337/312500000000 : ℚ)⟩, ⟨(4517903543487/5000000000000 : ℚ),(361432283479/400000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-163886416299/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (599650964451/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(743487573722257/5330705000000000000 : ℚ), (2462153523343/27746000000000000 : ℚ), (-196436674049133071/133070000000000000 : ℚ)]
          pairSlope := ![(-3531814600743/260288330078125 : ℚ), (-35591104121949/3468250000000000 : ℚ), (3208592159743/1299511718750 : ℚ)]
          pairLower := ![(-341/3744 : ℚ), (-9/116 : ℚ), (499/544 : ℚ)]
          pairUpper := ![(905/90112 : ℚ), (47/5560 : ℚ), (49313/51200 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11706172591/10000000000000 : ℚ),(731635787/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68142155051/5000000000000 : ℚ),(136284310103/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13753112073/10000000000000 : ℚ),(6876556037/5000000000000 : ℚ)⟩, ⟨(2212317421/2500000000000 : ℚ),(1769853937/2000000000000 : ℚ)⟩, ⟨(3943206587073/5000000000000 : ℚ),(7886413174147/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7999657/2500000000000 : ℚ),(31998629/10000000000000 : ℚ)⟩, ⟨(3984221/2000000000000 : ℚ),(9960553/5000000000000 : ℚ)⟩, ⟨(450942873291/500000000000 : ℚ),(9018857465821/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/64 : ℚ)
        (.cell
          { offset := ![(-1234572471923/40000000000000 : ℚ), (-305949118125173/200000000000000 : ℚ), (-17/10 : ℚ), (-13934208233/8000000000000 : ℚ)]
            slope := ![(-43272641611809/200000000000000 : ℚ), (505286872925301/200000000000000 : ℚ), (27/10 : ℚ), (1416358835253/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7347092266453/24430000000000000 : ℚ), (-80409788312559/147830000000000000 : ℚ), (-11292166853417/7031250000000 : ℚ)]
            pairSlope := ![(-413853128247/23857421875000 : ℚ), (-461311900767/23098437500000 : ℚ), (18323416853417/7031250000000 : ℚ)]
            pairLower := ![(-199/2496 : ℚ), (-9/116 : ℚ), (1043/1088 : ℚ)]
            pairUpper := ![(-19/1024 : ℚ), (-353/11120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(2249625868567/2500000000000 : ℚ),(8998503474269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5122870673/5000000000000 : ℚ),(10245741347/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(9357164313431/10000000000000 : ℚ),(1169645539179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131144336597/10000000000000 : ℚ),(65572168299/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(676430147/625000000000 : ℚ),(10822882353/10000000000000 : ℚ)⟩, ⟨(5027918263/5000000000000 : ℚ),(10055836527/10000000000000 : ℚ)⟩, ⟨(4461075974899/5000000000000 : ℚ),(8922151949799/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(211263679/10000000000000 : ℚ),(660199/31250000000 : ℚ)⟩, ⟨(450275983/5000000000000 : ℚ),(900551967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2359908222011/80000000000000 : ℚ), (-125733100753299/80000000000000 : ℚ), (-7/4 : ℚ), (-126273179519/80000000000000 : ℚ)]
            slope := ![(-3273646085281/16000000000000 : ℚ), (41091144144919/16000000000000 : ℚ), (11/4 : ℚ), (2539872487559/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1629004475409/6107500000000000 : ℚ), (-2865126917021/5913200000000000 : ℚ), (-258048212139/156250000000 : ℚ)]
            pairSlope := ![(-182601393741/11928710937500 : ℚ), (-4077056162283/230984375000000 : ℚ), (414298212139/156250000000 : ℚ)]
            pairLower := ![(-199/2496 : ℚ), (-9/116 : ℚ), (1043/1088 : ℚ)]
            pairUpper := ![(-19/1024 : ℚ), (-353/11120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(8980935768091/10000000000000 : ℚ),(2245233942023/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9019512821/10000000000000 : ℚ),(4509756411/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(2334724099143/2500000000000 : ℚ),(9338896396573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57724374717/5000000000000 : ℚ),(23089749887/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9537254291/10000000000000 : ℚ),(2384313573/2500000000000 : ℚ)⟩, ⟨(2212317421/2500000000000 : ℚ),(1769853937/2000000000000 : ℚ)⟩, ⟨(278229008187/312500000000 : ℚ),(1780665652397/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(173080253/10000000000000 : ℚ),(86540127/5000000000000 : ℚ)⟩, ⟨(37893287/500000000000 : ℚ),(757865741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-951666566753/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (13333772076993/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(19984908041677/265190000000000000 : ℚ), (2031905607487/73573750000000000 : ℚ), (-2178468381071/1353515625000 : ℚ)]
            pairSlope := ![(-555915580077/258974609375000 : ℚ), (-1091789888307/367868750000000 : ℚ), (3531984006071/1353515625000 : ℚ)]
            pairLower := ![(-1567/39936 : ℚ), (-69/1856 : ℚ), (16715/17408 : ℚ)]
            pairUpper := ![(119/5632 : ℚ), (47/5560 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13995096569/5000000000000 : ℚ),(27990193139/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(246921705129/10000000000000 : ℚ),(24692170513/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1595886381/10000000000000 : ℚ),(797943191/5000000000000 : ℚ)⟩, ⟨(43110399/312500000000 : ℚ),(1379532769/10000000000000 : ℚ)⟩, ⟨(2240295293671/2500000000000 : ℚ),(1792236234937/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(75011467/2500000000000 : ℚ),(300045869/10000000000000 : ℚ)⟩, ⟨(25290783/10000000000000 : ℚ),(790337/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-351444104421/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4871966344817/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8431768660113/132595000000000000 : ℚ), (6857375469587/294295000000000000 : ℚ), (-36368363939/21972656250 : ℚ)]
            pairSlope := ![(-476154443193/258974609375000 : ℚ), (-231830827659/91967187500000 : ℚ), (58341020189/21972656250 : ℚ)]
            pairLower := ![(-1567/39936 : ℚ), (-69/1856 : ℚ), (16715/17408 : ℚ)]
            pairUpper := ![(119/5632 : ℚ), (47/5560 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12551575157/5000000000000 : ℚ),(5020630063/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221453015673/10000000000000 : ℚ),(110726507837/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(339333861/2500000000000 : ℚ),(271467089/2000000000000 : ℚ)⟩, ⟨(234032177/2000000000000 : ℚ),(585080443/5000000000000 : ℚ)⟩, ⟨(8942997987163/10000000000000 : ℚ),(2235749496791/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(247418327/10000000000000 : ℚ),(30927291/1250000000000 : ℚ)⟩, ⟨(3984221/2000000000000 : ℚ),(9960553/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 0 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (125/128 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (125/128 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2523577538649/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (24638894806527/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(23103853960787/173010000000000000 : ℚ), (-391560320261/2296000000000000 : ℚ), (-4071987210026187/2785000000000000 : ℚ)]
          pairSlope := ![(421456458521/27032812500000 : ℚ), (5875960075869/287000000000000 : ℚ), (2672447660337/1087890625000 : ℚ)]
          pairLower := ![(-751/89344 : ℚ), (47/5560 : ℚ), (12313/13312 : ℚ)]
          pairUpper := ![(817/8960 : ℚ), (67/696 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37111434391/5000000000000 : ℚ),(74222868783/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1825103319/40000000000 : ℚ),(456275829751/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24908711/10000000000000 : ℚ),(3113589/1250000000000 : ℚ)⟩, ⟨(25290783/10000000000000 : ℚ),(790337/312500000000 : ℚ)⟩, ⟨(4050377900011/5000000000000 : ℚ),(8100755800023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15551343941/10000000000000 : ℚ),(7775671971/5000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-948923682473/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9166755715403/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(8182874597029/69204000000000000 : ℚ), (-4034888416487/26547500000000000 : ℚ), (-8360226294426633/5570000000000000 : ℚ)]
          pairSlope := ![(3739613325721/270328125000000 : ℚ), (24178748178597/1327375000000000 : ℚ), (13572010521563/5439453125000 : ℚ)]
          pairLower := ![(-751/89344 : ℚ), (47/5560 : ℚ), (12313/13312 : ℚ)]
          pairUpper := ![(817/8960 : ℚ), (67/696 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8472532879/1250000000000 : ℚ),(67780263033/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13020959823/312500000000 : ℚ),(416670714337/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(612957/312500000000 : ℚ),(156917/80000000000 : ℚ)⟩, ⟨(3984221/2000000000000 : ℚ),(9960553/5000000000000 : ℚ)⟩, ⟨(8069220235389/10000000000000 : ℚ),(806922023539/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13796331747/10000000000000 : ℚ),(3449082937/2500000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-2922121403569/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (27021972451797/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1394789977103029/31043370000000000000 : ℚ), (-391560320261/2296000000000000 : ℚ), (-1312684922599/812988281250 : ℚ)]
          pairSlope := ![(633071981717/30315791015625 : ℚ), (5875960075869/287000000000000 : ℚ), (2125673203849/812988281250 : ℚ)]
          pairLower := ![(385/178688 : ℚ), (47/5560 : ℚ), (25625/26624 : ℚ)]
          pairUpper := ![(71/700 : ℚ), (67/696 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42972373581/5000000000000 : ℚ),(85944747163/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100081379451/2000000000000 : ℚ),(62550862157/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(315541/5000000000000 : ℚ),(631083/10000000000000 : ℚ)⟩, ⟨(25290783/10000000000000 : ℚ),(790337/312500000000 : ℚ)⟩, ⟨(9018920059761/10000000000000 : ℚ),(4509460029881/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10365800301/5000000000000 : ℚ),(20731600603/10000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1101773129811/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10080701858161/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-414767522891663/10347790000000000000 : ℚ), (-4034888416487/26547500000000000 : ℚ), (-180002149169/108398437500 : ℚ)]
          pairSlope := ![(7528390900219/404210546875000 : ℚ), (24178748178597/1327375000000000 : ℚ), (288400586669/108398437500 : ℚ)]
          pairLower := ![(385/178688 : ℚ), (47/5560 : ℚ), (25625/26624 : ℚ)]
          pairUpper := ![(71/700 : ℚ), (67/696 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78698080699/10000000000000 : ℚ),(786980807/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18328548833/400000000000 : ℚ),(229106860413/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(116063/2500000000000 : ℚ),(464253/10000000000000 : ℚ)⟩, ⟨(3984221/2000000000000 : ℚ),(9960553/5000000000000 : ℚ)⟩, ⟨(4500845138457/5000000000000 : ℚ),(1800338055383/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(369803353/200000000000 : ℚ),(18490167651/10000000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2504563922309/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (24521847324309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(222598633378849/2649870000000000000 : ℚ), (-354300201427/4810000000000000 : ℚ), (-8449024208316561/5810000000000000 : ℚ)]
          pairSlope := ![(22939922859887/1293881835937500 : ℚ), (1339198390853/75156250000000 : ℚ), (1736387802864/709228515625 : ℚ)]
          pairLower := ![(-845/179456 : ℚ), (23/5536 : ℚ), (3069/3328 : ℚ)]
          pairUpper := ![(1081/11264 : ℚ), (63/692 : ℚ), (989/1024 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18415911193/2500000000000 : ℚ),(73663644773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(454108283783/10000000000000 : ℚ),(56763535473/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2604933/5000000000000 : ℚ),(5209867/10000000000000 : ℚ)⟩, ⟨(1857829/5000000000000 : ℚ),(3715659/10000000000000 : ℚ)⟩, ⟨(4017599538961/5000000000000 : ℚ),(8035199077923/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1115935923/625000000000 : ℚ),(17854974769/10000000000000 : ℚ)⟩, ⟨(774288899/500000000000 : ℚ),(15485777981/10000000000000 : ℚ)⟩, ⟨(4551872709073/5000000000000 : ℚ),(9103745418147/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-941642231751/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9121931236429/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(197819796102539/2649870000000000000 : ℚ), (-314529459549/4810000000000000 : ℚ), (-271016121126651/181562500000000 : ℚ)]
          pairSlope := ![(8161619296633/517552734375000 : ℚ), (297003493773/18789062500000 : ℚ), (1410778824351/567382812500 : ℚ)]
          pairLower := ![(-845/179456 : ℚ), (23/5536 : ℚ), (3069/3328 : ℚ)]
          pairUpper := ![(1081/11264 : ℚ), (63/692 : ℚ), (989/1024 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67260159409/10000000000000 : ℚ),(6726015941/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414633238019/10000000000000 : ℚ),(20731661901/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(996349/2500000000000 : ℚ),(3985397/10000000000000 : ℚ)⟩, ⟨(1412317/5000000000000 : ℚ),(564927/2000000000000 : ℚ)⟩, ⟨(8002714429847/10000000000000 : ℚ),(1000339303731/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(15880562941/10000000000000 : ℚ),(7940281471/5000000000000 : ℚ)⟩, ⟨(6868545121/5000000000000 : ℚ),(13737090243/10000000000000 : ℚ)⟩, ⟨(9087928910117/10000000000000 : ℚ),(4543964455059/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-2915159205583/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (5396283533349/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-28355042751417/198227500000000000 : ℚ), (-354300201427/4810000000000000 : ℚ), (-40759861691/25292968750 : ℚ)]
          pairSlope := ![(182446804932799/7743261718750000 : ℚ), (1339198390853/75156250000000 : ℚ), (66052830441/25292968750 : ℚ)]
          pairLower := ![(2195/358912 : ℚ), (23/5536 : ℚ), (6397/6656 : ℚ)]
          pairUpper := ![(75/704 : ℚ), (63/692 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85739976633/10000000000000 : ℚ),(42869988317/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(499655882717/10000000000000 : ℚ),(249827941359/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5276861/5000000000000 : ℚ),(10553723/10000000000000 : ℚ)⟩, ⟨(1857829/5000000000000 : ℚ),(3715659/10000000000000 : ℚ)⟩, ⟨(8983802608599/10000000000000 : ℚ),(44919013043/50000000000 : ℚ)⟩]
          upperPowers := ![⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(774288899/500000000000 : ℚ),(15485777981/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1099099510121/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (2013025606097/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-101511931688219/792910000000000000 : ℚ), (-314529459549/4810000000000000 : ℚ), (-1676701732241/1011718750000 : ℚ)]
          pairSlope := ![(163130994356077/7743261718750000 : ℚ), (297003493773/18789062500000 : ℚ), (2688420482241/1011718750000 : ℚ)]
          pairLower := ![(2195/358912 : ℚ), (23/5536 : ℚ), (6397/6656 : ℚ)]
          pairUpper := ![(75/704 : ℚ), (63/692 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9813388483/1250000000000 : ℚ),(15701421573/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457505819567/10000000000000 : ℚ),(28594113723/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8179523/10000000000000 : ℚ),(2044881/2500000000000 : ℚ)⟩, ⟨(1412317/5000000000000 : ℚ),(564927/2000000000000 : ℚ)⟩, ⟨(4482996061107/5000000000000 : ℚ),(1793198424443/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(6868545121/5000000000000 : ℚ),(13737090243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 1 (3/4 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 3 (15/16 : ℚ)
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2310777163303/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (23309474559579/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(5898751786619/35324000000000000 : ℚ), (-274239526669/2420000000000000 : ℚ), (-1748885525662779/1195000000000000 : ℚ)]
        pairSlope := ![(9471588030747/689921875000000 : ℚ), (1136357681149/60500000000000 : ℚ), (5736880100389/2333984375000 : ℚ)]
        pairLower := ![(-3/256 : ℚ), (17/2792 : ℚ), (16113/17408 : ℚ)]
        pairUpper := ![(15559/179456 : ℚ), (259/2792 : ℚ), (495/512 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67964034213/10000000000000 : ℚ),(33982017107/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13489279259/312500000000 : ℚ),(431656936289/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(10428947/10000000000000 : ℚ),(2607237/2500000000000 : ℚ)⟩, ⟨(253632177463/312500000000 : ℚ),(8116229678817/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(13572629163/10000000000000 : ℚ),(3393157291/2500000000000 : ℚ)⟩, ⟨(2036328119/1250000000000 : ℚ),(16290624953/10000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-867489460009/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8658016838031/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(26019354885697/176620000000000000 : ℚ), (-243805513843/2420000000000000 : ℚ), (-3590711326096851/2390000000000000 : ℚ)]
        pairSlope := ![(1677030330887/137984375000000 : ℚ), (5045331331683/302500000000000 : ℚ), (1165408314301/466796875000 : ℚ)]
        pairLower := ![(-3/256 : ℚ), (17/2792 : ℚ), (16113/17408 : ℚ)]
        pairUpper := ![(15559/179456 : ℚ), (259/2792 : ℚ), (495/512 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7745441607/1250000000000 : ℚ),(61963532857/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39354621991/1000000000000 : ℚ),(393546219911/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(8081037/10000000000000 : ℚ),(4040519/5000000000000 : ℚ)⟩, ⟨(1616983918189/2000000000000 : ℚ),(4042459795473/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(240212257/200000000000 : ℚ),(12010612851/10000000000000 : ℚ)⟩, ⟨(3616154451/2500000000000 : ℚ),(2892923561/2000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
    )
    (.split 0 (251/256 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-2738508860119/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (5188018248189/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-24956531580129/3500330000000000000 : ℚ), (-454450224923313/3325180000000000000 : ℚ), (-10214433819313/6323242187500 : ℚ)]
          pairSlope := ![(5169189080613/273463281250000 : ℚ), (7911622827462137/415647500000000000 : ℚ), (16537676006813/6323242187500 : ℚ)]
          pairLower := ![(45/119296 : ℚ), (81/11144 : ℚ), (33521/34816 : ℚ)]
          pairUpper := ![(271/2804 : ℚ), (259/2792 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80544378237/10000000000000 : ℚ),(40272189119/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(480372060017/10000000000000 : ℚ),(240186030009/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5711/10000000000000 : ℚ),(357/625000000000 : ℚ)⟩, ⟨(16822811/10000000000000 : ℚ),(4205703/2500000000000 : ℚ)⟩, ⟨(902719552901/1000000000000 : ℚ),(9027195529011/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9098849143/5000000000000 : ℚ),(18197698287/10000000000000 : ℚ)⟩, ⟨(2036328119/1250000000000 : ℚ),(16290624953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-206260534751/16000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (9665477073417/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11102537554677/1750165000000000000 : ℚ), (-404155439566077/3325180000000000000 : ℚ), (-10505007411121/6323242187500 : ℚ)]
          pairSlope := ![(57489962896639/3418291015625000 : ℚ), (7025681570557237/415647500000000000 : ℚ), (16828249598621/6323242187500 : ℚ)]
          pairLower := ![(45/119296 : ℚ), (81/11144 : ℚ), (33521/34816 : ℚ)]
          pairUpper := ![(271/2804 : ℚ), (259/2792 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14732895339/2000000000000 : ℚ),(9208059587/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(439339866973/10000000000000 : ℚ),(219669933487/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3851/10000000000000 : ℚ),(963/2500000000000 : ℚ)⟩, ⟨(13151363/10000000000000 : ℚ),(3287841/2500000000000 : ℚ)⟩, ⟨(4505051482393/5000000000000 : ℚ),(9010102964787/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16191087669/10000000000000 : ℚ),(1619108767/1000000000000 : ℚ)⟩, ⟨(3616154451/2500000000000 : ℚ),(2892923561/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1930649457611/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (20815505879481/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(195450998317/20295000000000000 : ℚ), (-1096891240479/25733750000000000 : ℚ), (-12085055599733/7479492187500 : ℚ)]
            pairSlope := ![(10923073763/1585546875000 : ℚ), (784362726507873/109368437500000000 : ℚ), (19564547787233/7479492187500 : ℚ)]
            pairLower := ![(-5/3584 : ℚ), (17/2792 : ℚ), (199189/206848 : ℚ)]
            pairUpper := ![(53/976 : ℚ), (1139/22368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2271352303/400000000000 : ℚ),(7097975947/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385472331101/10000000000000 : ℚ),(192736165551/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7807/400000000000 : ℚ),(24397/1250000000000 : ℚ)⟩, ⟨(10428947/10000000000000 : ℚ),(2607237/2500000000000 : ℚ)⟩, ⟨(4515729015167/5000000000000 : ℚ),(1806291606067/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(153493621/400000000000 : ℚ),(1918670263/5000000000000 : ℚ)⟩, ⟨(322567597/1000000000000 : ℚ),(3225675971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-722377334529/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (1541194504223/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(506706956219/60885000000000000 : ℚ), (-541607372263/14705000000000000 : ℚ), (-1035741381109/623291015625 : ℚ)]
            pairSlope := ![(7081921819/1189160156250 : ℚ), (96584098993029/15624062500000000 : ℚ), (1659032396734/623291015625 : ℚ)]
            pairLower := ![(-5/3584 : ℚ), (17/2792 : ℚ), (199189/206848 : ℚ)]
            pairUpper := ![(53/976 : ℚ), (1139/22368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12899595259/2500000000000 : ℚ),(51598381037/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43783934779/1250000000000 : ℚ),(350271478233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(140493/10000000000000 : ℚ),(70247/5000000000000 : ℚ)⟩, ⟨(8081037/10000000000000 : ℚ),(4040519/5000000000000 : ℚ)⟩, ⟨(9014436199959/10000000000000 : ℚ),(225360904999/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3317199893/10000000000000 : ℚ),(1658599947/5000000000000 : ℚ)⟩, ⟨(277949289/1000000000000 : ℚ),(2779492891/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3447376857381/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (5997199174947/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-56489929703279/60187500000000000 : ℚ), (-955701472114117/871205000000000000 : ℚ), (-29048557789178/17940673828125 : ℚ)]
            pairSlope := ![(6583641599227/235107421875000 : ℚ), (1582106991139881/54450312500000000 : ℚ), (46989231617303/17940673828125 : ℚ)]
            pairLower := ![(281/7168 : ℚ), (259/5584 : ℚ), (398999/413696 : ℚ)]
            pairUpper := ![(23/244 : ℚ), (509/5592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5069671849/500000000000 : ℚ),(101393436981/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(277648109951/5000000000000 : ℚ),(555296219903/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(795980589/5000000000000 : ℚ),(1591961179/10000000000000 : ℚ)⟩, ⟨(2507013987/10000000000000 : ℚ),(626753497/2500000000000 : ℚ)⟩, ⟨(9069520165993/10000000000000 : ℚ),(4534760082997/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17010325579/10000000000000 : ℚ),(850516279/500000000000 : ℚ)⟩, ⟨(15477708849/10000000000000 : ℚ),(309554177/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1303803482909/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (11220744004943/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-203295172548913/240750000000000000 : ℚ), (-1721737033936693/1742410000000000000 : ℚ), (-519585716927/312011718750 : ℚ)]
            pairSlope := ![(2938146161293/117553710937500 : ℚ), (112994409537909/4356025000000000 : ℚ), (831597435677/312011718750 : ℚ)]
            pairLower := ![(281/7168 : ℚ), (259/5584 : ℚ), (398999/413696 : ℚ)]
            pairUpper := ![(23/244 : ℚ), (509/5592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46564410103/5000000000000 : ℚ),(93128820207/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255016909203/5000000000000 : ℚ),(510033818407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(135393523/1000000000000 : ℚ),(1353935231/10000000000000 : ℚ)⟩, ⟨(2150178301/10000000000000 : ℚ),(1075089151/5000000000000 : ℚ)⟩, ⟨(2263282908161/2500000000000 : ℚ),(1810626326529/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3778935987/2500000000000 : ℚ),(15115743949/10000000000000 : ℚ)⟩, ⟨(429056243/312500000000 : ℚ),(13729799777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111Data : CertificateTree :=
  (.split 3 (15/16 : ℚ)
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2297920781451/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (23227736052069/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(377031070719519/2624125000000000000 : ℚ), (-30123848749571/552190000000000000 : ℚ), (-135275466612532829/92805000000000000 : ℚ)]
        pairSlope := ![(9729897763014/640655517578125 : ℚ), (14610231552029/862796875000000 : ℚ), (4444196118547/1812597656250 : ℚ)]
        pairLower := ![(-277/29952 : ℚ), (3/928 : ℚ), (4019/4352 : ℚ)]
        pairUpper := ![(4069/45056 : ℚ), (247/2780 : ℚ), (24733/25600 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13517181067/2000000000000 : ℚ),(8448238167/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(430143260223/10000000000000 : ℚ),(6720988441/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(32236333/10000000000000 : ℚ),(16118167/5000000000000 : ℚ)⟩, ⟨(188733/1000000000000 : ℚ),(1887331/10000000000000 : ℚ)⟩, ⟨(8066007521621/10000000000000 : ℚ),(4033003760811/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(15152512577/10000000000000 : ℚ),(7576256289/5000000000000 : ℚ)⟩, ⟨(7249880183/5000000000000 : ℚ),(14499760367/10000000000000 : ℚ)⟩, ⟨(1822340145197/2000000000000 : ℚ),(4555850362993/5000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-862573917937/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8626764727537/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(41698555340187/328015625000000000 : ℚ), (-26704291925999/552190000000000000 : ℚ), (-277719372014826551/185610000000000000 : ℚ)]
        pairSlope := ![(8629680749976/640655517578125 : ℚ), (3236222310127/215699218750000 : ℚ), (18054847908779/7250390625000 : ℚ)]
        pairLower := ![(-277/29952 : ℚ), (3/928 : ℚ), (4019/4352 : ℚ)]
        pairUpper := ![(4069/45056 : ℚ), (247/2780 : ℚ), (24733/25600 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15403105677/2500000000000 : ℚ),(61612422709/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392125669433/10000000000000 : ℚ),(196062834717/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(25506351/10000000000000 : ℚ),(1594147/625000000000 : ℚ)⟩, ⟨(708429/5000000000000 : ℚ),(1416859/10000000000000 : ℚ)⟩, ⟨(2008491912427/2500000000000 : ℚ),(8033967649709/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(13436043647/10000000000000 : ℚ),(104969091/78125000000 : ℚ)⟩, ⟨(1284675473/1000000000000 : ℚ),(12846754731/10000000000000 : ℚ)⟩, ⟨(1819203505339/2000000000000 : ℚ),(1137002190837/1250000000000 : ℚ)⟩] }
    )
    (.split 0 (251/256 : ℚ)
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-2026046660943/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (4291461274401/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2613583310323/78510000000000000 : ℚ), (-80253209346433/3469590000000000000 : ℚ), (-5245346233393/3251953125000 : ℚ)]
            pairSlope := ![(698752343267/76669921875000 : ℚ), (137430233023739/21684937500000000 : ℚ), (8497299358393/3251953125000 : ℚ)]
            pairLower := ![(115/31232 : ℚ), (41/11104 : ℚ), (8371/8704 : ℚ)]
            pairUpper := ![(685/11264 : ℚ), (541/11120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59589607673/10000000000000 : ℚ),(29794803837/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397357525407/10000000000000 : ℚ),(12417422669/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(670509/2500000000000 : ℚ),(2682037/10000000000000 : ℚ)⟩, ⟨(2702227/10000000000000 : ℚ),(675557/2500000000000 : ℚ)⟩, ⟨(9000317722541/10000000000000 : ℚ),(4500158861271/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5209480421/10000000000000 : ℚ),(2604740211/5000000000000 : ℚ)⟩, ⟨(285200111/1000000000000 : ℚ),(2852001111/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-758748797853/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (1590133448409/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-284336918689/9813750000000000 : ℚ), (-7677823214917/385510000000000000 : ℚ), (-1198759287681/722656250000 : ℚ)]
            pairSlope := ![(151877153461/19167480468750 : ℚ), (13129379861831/2409437500000000 : ℚ), (1921415537681/722656250000 : ℚ)]
            pairLower := ![(115/31232 : ℚ), (41/11104 : ℚ), (8371/8704 : ℚ)]
            pairUpper := ![(685/11264 : ℚ), (541/11120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27098171351/5000000000000 : ℚ),(54196342703/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361393965547/10000000000000 : ℚ),(90348491387/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2026607/10000000000000 : ℚ),(126663/625000000000 : ℚ)⟩, ⟨(2042147/10000000000000 : ℚ),(510537/2500000000000 : ℚ)⟩, ⟨(4491390004731/5000000000000 : ℚ),(8982780009463/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4528916427/10000000000000 : ℚ),(1132229107/2500000000000 : ℚ)⟩, ⟨(245190881/1000000000000 : ℚ),(2451908811/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3578661936621/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (30700013737167/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-115388124462239/96922500000000000 : ℚ), (-6868727228210027/6909390000000000000 : ℚ), (-2017443295037/1248046875000 : ℚ)]
            pairSlope := ![(3025785096631/94650878906250 : ℚ), (29697844442599/1079592187500000 : ℚ), (3265490170037/1248046875000 : ℚ)]
            pairLower := ![(2753/62464 : ℚ), (979/22208 : ℚ), (16769/17408 : ℚ)]
            pairUpper := ![(283/2816 : ℚ), (247/2780 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2631369071/250000000000 : ℚ),(105254762841/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56851877291/1000000000000 : ℚ),(568518772911/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2184119183/10000000000000 : ℚ),(136507449/625000000000 : ℚ)⟩, ⟨(1092717153/5000000000000 : ℚ),(2185434307/10000000000000 : ℚ)⟩, ⟨(4519780857347/5000000000000 : ℚ),(1807912342939/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20221586227/10000000000000 : ℚ),(5055396557/2500000000000 : ℚ)⟩, ⟨(7249880183/5000000000000 : ℚ),(14499760367/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1354392811503/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (11495883081221/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-208444824522731/193845000000000000 : ℚ), (-1235423071752907/1381878000000000000 : ℚ), (-1296787465204/780029296875 : ℚ)]
            pairSlope := ![(2710590282653/94650878906250 : ℚ), (264730269786529/10795921875000000 : ℚ), (2076816762079/780029296875 : ℚ)]
            pairLower := ![(2753/62464 : ℚ), (979/22208 : ℚ), (16769/17408 : ℚ)]
            pairUpper := ![(283/2816 : ℚ), (247/2780 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96742343677/10000000000000 : ℚ),(48371171839/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104508028011/2000000000000 : ℚ),(65317517507/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(373693161/2000000000000 : ℚ),(934232903/5000000000000 : ℚ)⟩, ⟨(233701463/1250000000000 : ℚ),(373922341/2000000000000 : ℚ)⟩, ⟨(9022674464903/10000000000000 : ℚ),(1127834308113/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(18026977177/10000000000000 : ℚ),(9013488589/5000000000000 : ℚ)⟩, ⟨(1284675473/1000000000000 : ℚ),(12846754731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1927128288037/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (20791594621701/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2478048663107/247805000000000000 : ℚ), (-1844260270523/95405000000000000 : ℚ), (-12361518105661/7660156250000 : ℚ)]
            pairSlope := ![(77427786579/9679882812500 : ℚ), (108011448411853/17888437500000000 : ℚ), (20021674355661/7660156250000 : ℚ)]
            pairLower := ![(25/19968 : ℚ), (3/928 : ℚ), (49751/51712 : ℚ)]
            pairUpper := ![(1299/22528 : ℚ), (1059/22288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14170060941/2500000000000 : ℚ),(11336048753/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385029530031/10000000000000 : ℚ),(24064345627/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5829/400000000000 : ℚ),(72863/5000000000000 : ℚ)⟩, ⟨(188733/1000000000000 : ℚ),(1887331/10000000000000 : ℚ)⟩, ⟨(4504414001097/5000000000000 : ℚ),(1801765600439/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9024509/20000000000 : ℚ),(4512254501/10000000000000 : ℚ)⟩, ⟨(2675636579/10000000000000 : ℚ),(133781829/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-721035468311/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (2462995293/25600000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1074575385487/123902500000000000 : ℚ), (-3171503409651/190810000000000000 : ℚ), (-63564680410027/38300781250000 : ℚ)]
            pairSlope := ![(839177106339/120998535156250 : ℚ), (9275761639067/1788843750000000 : ℚ), (101865461660027/38300781250000 : ℚ)]
            pairLower := ![(25/19968 : ℚ), (3/928 : ℚ), (49751/51712 : ℚ)]
            pairUpper := ![(1299/22528 : ℚ), (1059/22288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51502533449/10000000000000 : ℚ),(1030050669/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(349857285937/10000000000000 : ℚ),(174928642969/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(104331/10000000000000 : ℚ),(26083/2500000000000 : ℚ)⟩, ⟨(708429/5000000000000 : ℚ),(1416859/10000000000000 : ℚ)⟩, ⟨(280982221021/312500000000 : ℚ),(8991431072673/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3912351913/10000000000000 : ℚ),(1956175957/5000000000000 : ℚ)⟩, ⟨(71798999/312500000000 : ℚ),(2297567969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3442513661023/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (29959354895193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32591597860607/30606250000000000 : ℚ), (-22914570987001/23763125000000000 : ℚ), (-1485731898448/918701171875 : ℚ)]
            pairSlope := ![(7180293147027/239111328125000 : ℚ), (80108090005293/2970390625000000 : ℚ), (2404433070323/918701171875 : ℚ)]
            pairLower := ![(1667/39936 : ℚ), (81/1856 : ℚ), (99661/103424 : ℚ)]
            pairUpper := ![(549/5632 : ℚ), (489/5572 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101250401793/10000000000000 : ℚ),(50625200897/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(554802868429/10000000000000 : ℚ),(55480286843/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(943000237/5000000000000 : ℚ),(75440019/400000000000 : ℚ)⟩, ⟨(2126909577/10000000000000 : ℚ),(1063454789/5000000000000 : ℚ)⟩, ⟨(9047749279079/10000000000000 : ℚ),(226193731977/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(18623280537/10000000000000 : ℚ),(9311640269/5000000000000 : ℚ)⟩, ⟨(14025034191/10000000000000 : ℚ),(876564637/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1301930178161/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (11210481891367/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2938332434633/3060625000000000 : ℚ), (-41190652550881/47526250000000000 : ℚ), (-30560570401903/18374023437500 : ℚ)]
            pairSlope := ![(51369435117/1912890625000 : ℚ), (142734189243023/5940781250000000 : ℚ), (48934593839403/18374023437500 : ℚ)]
            pairLower := ![(1667/39936 : ℚ), (81/1856 : ℚ), (99661/103424 : ℚ)]
            pairUpper := ![(549/5632 : ℚ), (489/5572 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23248753181/2500000000000 : ℚ),(3719800509/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254783679349/5000000000000 : ℚ),(509567358699/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1609053/10000000000 : ℚ),(1609053001/10000000000000 : ℚ)⟩, ⟨(909315059/5000000000000 : ℚ),(1818630119/10000000000000 : ℚ)⟩, ⟨(9030998141793/10000000000000 : ℚ),(4515499070897/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(132614697/80000000000 : ℚ),(8288418563/5000000000000 : ℚ)⟩, ⟨(2483698139/2000000000000 : ℚ),(1552311337/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11111Data) reserveBounds (by decide +kernel)

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell11110Proof cell11111Proof

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![31/32,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![63/64,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![31/32,0,-1/4,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![63/64,1,-1/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![31/32,0,-1/4,3/4] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![63/64,1,-1/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart049
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![31/32,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![63/64,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart049.checkedPacket

#print axioms solution
