-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_003
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:54:45.937154+00:00
-- url     : https://prove2.me/submissions/be9c53f8-1d90-41cf-be73-6ae1c95ba55d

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
namespace HlawkaHalfFarEta12CoverPart011
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (7/8 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (13/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (13/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-51112711489/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-2115198691641/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-19991673069631/307500000000000 : ℚ), (2601076001019/1299687500000000 : ℚ), (-697548016052809/955000000000000 : ℚ)]
        pairSlope := ![(-2091191895631/4804687500000 : ℚ), (-1614151050743/16246093750000 : ℚ), (4901516194021/2984375000000 : ℚ)]
        pairLower := ![(-151/304 : ℚ), (-11/41 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-43/256 : ℚ), (7/352 : ℚ), (571/640 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751657521/5000000000000 : ℚ),(1503315043/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39170346141/10000000000000 : ℚ),(19585173071/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1511746883419/10000000000000 : ℚ),(75587344171/500000000000 : ℚ)⟩, ⟨(286578652831/10000000000000 : ℚ),(8955582901/312500000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(254741391/10000000000000 : ℚ),(15921337/625000000000 : ℚ)⟩, ⟨(3674528048901/5000000000000 : ℚ),(7349056097803/10000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-17880623919/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-732124128153/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-506893606308047/7995000000000000 : ℚ), (77822496344697/41590000000000000 : ℚ), (-70758423230929/95500000000000 : ℚ)]
        pairSlope := ![(-13164571734089/31230468750000 : ℚ), (-6046189305563/64984375000000 : ℚ), (4922687409159/2984375000000 : ℚ)]
        pairLower := ![(-151/304 : ℚ), (-11/41 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-43/256 : ℚ), (7/352 : ℚ), (571/640 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1277187421/10000000000000 : ℚ),(638593711/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33278369461/10000000000000 : ℚ),(16639184731/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1459769381501/10000000000000 : ℚ),(729884690751/5000000000000 : ℚ)⟩, ⟨(134166559331/5000000000000 : ℚ),(268333118663/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(104712201/5000000000000 : ℚ),(209424403/10000000000000 : ℚ)⟩, ⟨(3653628392699/5000000000000 : ℚ),(7307256785399/10000000000000 : ℚ)⟩] }
    )
    (.split 1 (1/4 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-635108507279/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (10336341326013/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4856424086959/550000000000000 : ℚ), (48299759638241/17210000000000000 : ℚ), (-146208278997733/158000000000000 : ℚ)]
          pairSlope := ![(-2998669739223/17187500000000 : ℚ), (2122786325297/107562500000000 : ℚ), (11522901409359/6171875000000 : ℚ)]
          pairLower := ![(-197/608 : ℚ), (-7/85 : ℚ), (269/384 : ℚ)]
          pairUpper := ![(-1/19 : ℚ), (13/88 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18679661977/10000000000000 : ℚ),(9339830989/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191413728259/10000000000000 : ℚ),(9570686413/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(477000843037/10000000000000 : ℚ),(238500421519/5000000000000 : ℚ)⟩, ⟨(1476534577/1250000000000 : ℚ),(11812276617/10000000000000 : ℚ)⟩, ⟨(3825047654647/10000000000000 : ℚ),(478130956831/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-232791353463/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (749713886911/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13828060657439/1650000000000000 : ℚ), (43553723558929/17210000000000000 : ℚ), (-29775845173627/31600000000000 : ℚ)]
          pairSlope := ![(-8508616182403/51562500000000 : ℚ), (38873207879/2151250000000 : ℚ), (2903098667253/1542968750000 : ℚ)]
          pairLower := ![(-197/608 : ℚ), (-7/85 : ℚ), (269/384 : ℚ)]
          pairUpper := ![(-1/19 : ℚ), (13/88 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16627953817/10000000000000 : ℚ),(8313976909/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21298689969/1250000000000 : ℚ),(170389519753/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(450865784829/10000000000000 : ℚ),(45086578483/1000000000000 : ℚ)⟩, ⟨(1303249531/1250000000000 : ℚ),(10425996249/10000000000000 : ℚ)⟩, ⟨(1878788561059/5000000000000 : ℚ),(3757577122119/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-74154235843/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (7365393889911/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7672839340133/3607500000000000 : ℚ), (7559138330997/2630000000000000 : ℚ), (-117619789794569/150000000000000 : ℚ)]
          pairSlope := ![(-30883038950957/225468750000000 : ℚ), (-1443294764079/328750000000000 : ℚ), (992032545751/585937500000 : ℚ)]
          pairLower := ![(-761/2528 : ℚ), (-5/41 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (3/28 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10905034681/10000000000000 : ℚ),(5452517341/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68198091573/5000000000000 : ℚ),(136396183147/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(391057379157/10000000000000 : ℚ),(195528689579/5000000000000 : ℚ)⟩, ⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-26910782379/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (2644637427553/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4821569229779/2405000000000000 : ℚ), (6784726117773/2630000000000000 : ℚ), (-59711338325897/75000000000000 : ℚ)]
          pairSlope := ![(-9695036403331/75156250000000 : ℚ), (-1319198566021/328750000000000 : ℚ), (3987895786409/2343750000000 : ℚ)]
          pairLower := ![(-761/2528 : ℚ), (-5/41 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (3/28 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1922198741/2000000000000 : ℚ),(4805496853/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120210792161/10000000000000 : ℚ),(60105396081/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(368273835299/10000000000000 : ℚ),(3682738353/100000000000 : ℚ)⟩, ⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-7/16 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-7/16 : ℚ)

private def cell010Data : CertificateTree :=
  (.cell
    { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-9978592197/200000000000000 : ℚ)]
      slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (151246157229/40000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-18696170310391/862000000000000 : ℚ), (2601076001019/1299687500000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
      pairSlope := ![(-4894833064131/16835937500000 : ℚ), (-1614151050743/16246093750000 : ℚ), (4583065980809/2031250000000 : ℚ)]
      pairLower := ![(-263/608 : ℚ), (-11/41 : ℚ), (51/64 : ℚ)]
      pairUpper := ![(-5/64 : ℚ), (7/352 : ℚ), (1 : ℚ)]
      anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73372001/2500000000000 : ℚ),(58697601/2000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14004273817/10000000000000 : ℚ),(7002136909/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(104073666961/1000000000000 : ℚ),(1040736669611/10000000000000 : ℚ)⟩, ⟨(286578652831/10000000000000 : ℚ),(8955582901/312500000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(254741391/10000000000000 : ℚ),(15921337/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-3386763573/80000000000000 : ℚ)]
      slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (253950903657/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-9006867239089/431000000000000 : ℚ), (77822496344697/41590000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
      pairSlope := ![(-18791197692093/67343750000000 : ℚ), (-6046189305563/64984375000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
      pairLower := ![(-263/608 : ℚ), (-11/41 : ℚ), (51/64 : ℚ)]
      pairUpper := ![(-5/64 : ℚ), (7/352 : ℚ), (1 : ℚ)]
      anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120955841/5000000000000 : ℚ),(241911683/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11543222893/10000000000000 : ℚ),(5771611447/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(998029699671/10000000000000 : ℚ),(124753712459/1250000000000 : ℚ)⟩, ⟨(134166559331/5000000000000 : ℚ),(268333118663/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(104712201/5000000000000 : ℚ),(209424403/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 1 (1/4 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 0 (25/32 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1945063497681/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (20913219612639/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1012655395969/200000000000000 : ℚ), (2718014959849/2390000000000000 : ℚ), (-2671780625183537/2022500000000000 : ℚ)]
            pairSlope := ![(-764460253003/6250000000000 : ℚ), (37086715083/1195000000000 : ℚ), (3646225353963/1580078125000 : ℚ)]
            pairLower := ![(-311/1184 : ℚ), (-1/30 : ℚ), (8463/9728 : ℚ)]
            pairUpper := ![(-51/1184 : ℚ), (13/88 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5720774993/1000000000000 : ℚ),(57207749931/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193640922339/5000000000000 : ℚ),(387281844679/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(270647147341/10000000000000 : ℚ),(135323573671/5000000000000 : ℚ)⟩, ⟨(102747819/1000000000000 : ℚ),(1027478191/10000000000000 : ℚ)⟩, ⟨(6865182759217/10000000000000 : ℚ),(3432591379609/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1026502197/5000000000000 : ℚ),(410600879/2000000000000 : ℚ)⟩, ⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-727870785919/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (7743212991107/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6182473170961/1300000000000000 : ℚ), (614274087209/597500000000000 : ℚ), (-273767692774153/202250000000000 : ℚ)]
            pairSlope := ![(-4650777075677/40625000000000 : ℚ), (337489840677/11950000000000 : ℚ), (7393494517429/3160156250000 : ℚ)]
            pairLower := ![(-311/1184 : ℚ), (-1/30 : ℚ), (8463/9728 : ℚ)]
            pairUpper := ![(-51/1184 : ℚ), (13/88 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51990770421/10000000000000 : ℚ),(25995385211/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87991056717/2500000000000 : ℚ),(351964226869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(126573821539/5000000000000 : ℚ),(253147643079/10000000000000 : ℚ)⟩, ⟨(866795303/10000000000000 : ℚ),(108349413/1250000000000 : ℚ)⟩, ⟨(1704382831251/2500000000000 : ℚ),(1363506265001/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(438571909/2500000000000 : ℚ),(1754287637/10000000000000 : ℚ)⟩, ⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-2817543002111/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (26408969596323/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3127624915381/2605000000000000 : ℚ), (2718014959849/2390000000000000 : ℚ), (-19185720601733/12353515625000 : ℚ)]
            pairSlope := ![(-3643351772599/40703125000000 : ℚ), (37086715083/1195000000000 : ℚ), (31539236226733/12353515625000 : ℚ)]
            pairLower := ![(-553/2368 : ℚ), (-1/30 : ℚ), (18191/19456 : ℚ)]
            pairUpper := ![(-1/74 : ℚ), (13/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3314756473/400000000000 : ℚ),(41434455913/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122263748131/2500000000000 : ℚ),(19562199701/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(197027691899/10000000000000 : ℚ),(1970276919/100000000000 : ℚ)⟩, ⟨(102747819/1000000000000 : ℚ),(1027478191/10000000000000 : ℚ)⟩, ⟨(130313128103/156250000000 : ℚ),(8340040198593/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17951649/2000000000000 : ℚ),(44879123/5000000000000 : ℚ)⟩, ⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-1061625566131/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (9845370736751/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5822630498783/5210000000000000 : ℚ), (614274087209/597500000000000 : ℚ), (-98587403253/61767578125 : ℚ)]
            pairSlope := ![(-3388009048033/40703125000000 : ℚ), (337489840677/11950000000000 : ℚ), (160354981378/61767578125 : ℚ)]
            pairLower := ![(-553/2368 : ℚ), (-1/30 : ℚ), (18191/19456 : ℚ)]
            pairUpper := ![(-1/74 : ℚ), (13/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75830397579/10000000000000 : ℚ),(3791519879/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44751685167/1000000000000 : ℚ),(447516851671/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(732832013/40000000000 : ℚ),(183208003251/10000000000000 : ℚ)⟩, ⟨(866795303/10000000000000 : ℚ),(108349413/1250000000000 : ℚ)⟩, ⟨(8312052827599/10000000000000 : ℚ),(20780132069/25000000000 : ℚ)⟩]
            upperPowers := ![⟨(9047379/1250000000000 : ℚ),(72379033/10000000000000 : ℚ)⟩, ⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-141749089837/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (11075513717547/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-105965596957181/7711375000000000 : ℚ), (66326543726751/142315000000000000 : ℚ), (-629149032961/449218750000 : ℚ)]
            pairSlope := ![(-759273905748957/4819609375000000 : ℚ), (-1062137084041/555917968750000 : ℚ), (1078367782961/449218750000 : ℚ)]
            pairLower := ![(-325/1216 : ℚ), (-11/173 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(-121/1212 : ℚ), (75/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10422727193/5000000000000 : ℚ),(20845454387/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5127552647/250000000000 : ℚ),(205102105881/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(283638005169/10000000000000 : ℚ),(28363800517/1000000000000 : ℚ)⟩, ⟨(5875377441/10000000000000 : ℚ),(2937688721/5000000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(19863849967/10000000000000 : ℚ),(1241490623/625000000000 : ℚ)⟩, ⟨(3642824453/10000000000000 : ℚ),(1821412227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-260310366901/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (4024805174401/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8023992217993349/616910000000000000 : ℚ), (28786824238339/71157500000000000 : ℚ), (-322705486333/224609375000 : ℚ)]
            pairSlope := ![(-1426738642426641/9639218750000000 : ℚ), (-3754988260023/2223671875000000 : ℚ), (547314861333/224609375000 : ℚ)]
            pairLower := ![(-325/1216 : ℚ), (-11/173 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(-121/1212 : ℚ), (75/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9296798817/5000000000000 : ℚ),(3718719527/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36589137949/2000000000000 : ℚ),(91472844873/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(53105794097/2000000000000 : ℚ),(132764485243/5000000000000 : ℚ)⟩, ⟨(5119211827/10000000000000 : ℚ),(1279802957/2500000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1106388317/625000000000 : ℚ),(17702213073/10000000000000 : ℚ)⟩, ⟨(1573008893/5000000000000 : ℚ),(3146017787/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-210903948849393/200000000000000 : ℚ), (-17/10 : ℚ), (-2503832480003/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (79954372381563/40000000000000 : ℚ), (27/10 : ℚ), (24517338017427/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1726435376495233/1190230000000000000 : ℚ), (-2812260858663/17285000000000000 : ℚ), (-894096785911/629882812500 : ℚ)]
            pairSlope := ![(-599196663558957/9298671875000000 : ℚ), (61153908012307/2160625000000000 : ℚ), (1523979598411/629882812500 : ℚ)]
            pairLower := ![(-449/2432 : ℚ), (1/173 : ℚ), (895/1024 : ℚ)]
            pairUpper := ![(-7/303 : ℚ), (21/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(3101528659549/5000000000000 : ℚ),(6203057319099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73642131763/10000000000000 : ℚ),(18410532941/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(3701591313961/5000000000000 : ℚ),(7403182627923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4540247781/100000000000 : ℚ),(454024778101/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(104463237217/10000000000000 : ℚ),(52231618609/5000000000000 : ℚ)⟩, ⟨(9063073/10000000000000 : ℚ),(4531537/5000000000000 : ℚ)⟩, ⟨(6952040803177/10000000000000 : ℚ),(3476020401589/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23864351/625000000000 : ℚ),(381829617/10000000000000 : ℚ)⟩, ⟨(16072295071/5000000000000 : ℚ),(32144590143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-86078203906979/80000000000000 : ℚ), (-7/4 : ℚ), (-941362139141/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (6457441816903/3200000000000 : ℚ), (11/4 : ℚ), (9120204478913/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-795650500805963/595115000000000000 : ℚ), (-5061484407771/34570000000000000 : ℚ), (-917420161547/629882812500 : ℚ)]
            pairSlope := ![(-550859383328583/9298671875000000 : ℚ), (10997823539263/432125000000000 : ℚ), (1547302974047/629882812500 : ℚ)]
            pairLower := ![(-449/2432 : ℚ), (1/173 : ℚ), (895/1024 : ℚ)]
            pairUpper := ![(-7/303 : ℚ), (21/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(6148443136211/10000000000000 : ℚ),(1537110784053/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33620076397/5000000000000 : ℚ),(13448030559/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(3669001032331/5000000000000 : ℚ),(7338002064663/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414554749041/10000000000000 : ℚ),(207277374521/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12000176441/1250000000000 : ℚ),(96001411529/10000000000000 : ℚ)⟩, ⟨(1751109/2500000000000 : ℚ),(7004437/10000000000000 : ℚ)⟩, ⟨(1381078810381/2000000000000 : ℚ),(3452697025953/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(316265909/10000000000000 : ℚ),(31626591/1000000000000 : ℚ)⟩, ⟨(28903020041/10000000000000 : ℚ),(14451510021/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (25/32 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1781640810601/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (19788980765499/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-172411925874811/90910000000000000 : ℚ), (76274565660941/53090000000000000 : ℚ), (-474268705822927/372500000000000 : ℚ)]
            pairSlope := ![(-414867532295357/4261406250000000 : ℚ), (253331755627899/13272500000000000 : ℚ), (2625754457513/1164062500000 : ℚ)]
            pairLower := ![(-1563/6464 : ℚ), (-37/676 : ℚ), (4151/4864 : ℚ)]
            pairUpper := ![(-3/152 : ℚ), (11/86 : ℚ), (121/128 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5240120031/1000000000000 : ℚ),(52401200311/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22903912923/625000000000 : ℚ),(366462606769/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43287808269/2000000000000 : ℚ),(108219520673/5000000000000 : ℚ)⟩, ⟨(784004529/2000000000000 : ℚ),(1960011323/5000000000000 : ℚ)⟩, ⟨(814778882159/1250000000000 : ℚ),(6518231057273/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(124801471/5000000000000 : ℚ),(249602943/10000000000000 : ℚ)⟩, ⟨(19390295871/5000000000000 : ℚ),(38780591743/10000000000000 : ℚ)⟩, ⟨(8591195102677/10000000000000 : ℚ),(4295597551339/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-665633006833/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (7315060558113/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-80434512903417/45455000000000000 : ℚ), (8534388224427/6636250000000000 : ℚ), (-728460239445379/558750000000000 : ℚ)]
            pairSlope := ![(-193246382361127/2130703125000000 : ℚ), (229646007553131/13272500000000000 : ℚ), (39905630274199/17460937500000 : ℚ)]
            pairLower := ![(-1563/6464 : ℚ), (-37/676 : ℚ), (4151/4864 : ℚ)]
            pairUpper := ![(-3/152 : ℚ), (11/86 : ℚ), (121/128 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11886303693/2500000000000 : ℚ),(47545214773/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332502752641/10000000000000 : ℚ),(166251376321/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(201608335099/10000000000000 : ℚ),(2016083351/100000000000 : ℚ)⟩, ⟨(847503179/2500000000000 : ℚ),(3390012717/10000000000000 : ℚ)⟩, ⟨(1616693596859/2500000000000 : ℚ),(6466774387437/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(205122633/10000000000000 : ℚ),(102561317/5000000000000 : ℚ)⟩, ⟨(34991224709/10000000000000 : ℚ),(3499122471/1000000000000 : ℚ)⟩, ⟨(8567070717657/10000000000000 : ℚ),(4283535358829/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-549480675579/40000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (25993106880561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1431999495922019/1638430000000000000 : ℚ), (76274565660941/53090000000000000 : ℚ), (-2671459249963/1740722656250 : ℚ)]
            pairSlope := ![(-210531121633527/3200058593750000 : ℚ), (253331755627899/13272500000000000 : ℚ), (4412181906213/1740722656250 : ℚ)]
            pairLower := ![(-8113/38784 : ℚ), (-37/676 : ℚ), (9015/9728 : ℚ)]
            pairUpper := ![(1/76 : ℚ), (11/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80805981701/10000000000000 : ℚ),(40402990851/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(481353831121/10000000000000 : ℚ),(240676915561/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36590469227/2500000000000 : ℚ),(146361876909/10000000000000 : ℚ)⟩, ⟨(784004529/2000000000000 : ℚ),(1960011323/5000000000000 : ℚ)⟩, ⟨(8142239197383/10000000000000 : ℚ),(1017779899673/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(19390295871/5000000000000 : ℚ),(38780591743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-1034714417293/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (9685812719407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(13227100426669/16384300000000000 : ℚ), (8534388224427/6636250000000000 : ℚ), (-10979670510993/6962890625000 : ℚ)]
            pairSlope := ![(-48675989278203/800014648437500 : ℚ), (229646007553131/13272500000000000 : ℚ), (17942561135993/6962890625000 : ℚ)]
            pairLower := ![(-8113/38784 : ℚ), (-37/676 : ℚ), (9015/9728 : ℚ)]
            pairUpper := ![(1/76 : ℚ), (11/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36954086331/5000000000000 : ℚ),(73908172663/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220132107259/5000000000000 : ℚ),(440264214519/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27069760271/2000000000000 : ℚ),(33837200339/2500000000000 : ℚ)⟩, ⟨(847503179/2500000000000 : ℚ),(3390012717/10000000000000 : ℚ)⟩, ⟨(1622261870821/2000000000000 : ℚ),(4055654677053/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(34991224709/10000000000000 : ℚ),(3499122471/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1038005432013/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (2816627318451/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-17759977697351/5417500000000000 : ℚ), (1217656237851/770000000000000 : ℚ), (-8592131731999551/6800000000000000 : ℚ)]
            pairSlope := ![(-7291039467089/67718750000000 : ℚ), (2618942975907/539000000000000 : ℚ), (59634583538481/26562500000000 : ℚ)]
            pairLower := ![(-2477/9920 : ℚ), (-7/85 : ℚ), (653/768 : ℚ)]
            pairUpper := ![(-1/32 : ℚ), (7/69 : ℚ), (4589/4864 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3816196441/1250000000000 : ℚ),(30529571529/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130399412891/5000000000000 : ℚ),(260798825783/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14753624311/625000000000 : ℚ),(236057988977/10000000000000 : ℚ)⟩, ⟨(1476534577/1250000000000 : ℚ),(11812276617/10000000000000 : ℚ)⟩, ⟨(1290685083787/2000000000000 : ℚ),(806678177367/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(5185757113/2500000000000 : ℚ),(20743028453/10000000000000 : ℚ)⟩, ⟨(8545866946601/10000000000000 : ℚ),(4272933473301/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-383945426533/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (5154055210183/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-66475442484733/21670000000000000 : ℚ), (2162747545467/1540000000000000 : ℚ), (-17593843070783557/13600000000000000 : ℚ)]
            pairSlope := ![(-425302035469/4232421875000 : ℚ), (9471450093057/2156000000000000 : ℚ), (120825139222827/53125000000000 : ℚ)]
            pairLower := ![(-2477/9920 : ℚ), (-7/85 : ℚ), (653/768 : ℚ)]
            pairUpper := ![(-1/32 : ℚ), (7/69 : ℚ), (4589/4864 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13712336661/5000000000000 : ℚ),(27424673323/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117137618413/5000000000000 : ℚ),(234275236827/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55059140601/2500000000000 : ℚ),(44047312481/2000000000000 : ℚ)⟩, ⟨(1303249531/1250000000000 : ℚ),(10425996249/10000000000000 : ℚ)⟩, ⟨(6401295759841/10000000000000 : ℚ),(3200647879921/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(18500548757/10000000000000 : ℚ),(9250274379/5000000000000 : ℚ)⟩, ⟨(2130258761113/2500000000000 : ℚ),(8521035044453/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-1725696651301/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (19395432560457/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(0 : ℚ), (1217656237851/770000000000000 : ℚ), (-687840497231/449218750000 : ℚ)]
            pairSlope := ![(-1019432903253/13540625000000 : ℚ), (2618942975907/539000000000000 : ℚ), (1137059247231/449218750000 : ℚ)]
            pairLower := ![(-4333/19840 : ℚ), (-7/85 : ℚ), (1421/1536 : ℚ)]
            pairUpper := ![(0 : ℚ), (7/69 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2537789193/500000000000 : ℚ),(50755783861/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71834935409/2000000000000 : ℚ),(179587338523/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(82212330907/5000000000000 : ℚ),(32884932363/2000000000000 : ℚ)⟩, ⟨(1476534577/1250000000000 : ℚ),(11812276617/10000000000000 : ℚ)⟩, ⟨(4052450627307/5000000000000 : ℚ),(1620980250923/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(5185757113/2500000000000 : ℚ),(20743028453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-644351088441/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (7165349560259/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(0 : ℚ), (2162747545467/1540000000000000 : ℚ), (-3533628127519/2246093750000 : ℚ)]
            pairSlope := ![(-4723794565381/67703125000000 : ℚ), (9471450093057/2156000000000000 : ℚ), (5779721877519/2246093750000 : ℚ)]
            pairLower := ![(-4333/19840 : ℚ), (-7/85 : ℚ), (1421/1536 : ℚ)]
            pairUpper := ![(0 : ℚ), (7/69 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2876567359/625000000000 : ℚ),(9205015549/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81424426821/2500000000000 : ℚ),(65139541457/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3047609397/200000000000 : ℚ),(152380469851/10000000000000 : ℚ)⟩, ⟨(1303249531/1250000000000 : ℚ),(10425996249/10000000000000 : ℚ)⟩, ⟨(4036713020413/5000000000000 : ℚ),(8073426040827/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(18500548757/10000000000000 : ℚ),(9250274379/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (25/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1553177760587/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (18150898873761/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1315111905149/785000000000000 : ℚ), (20715344867841/9410000000000000 : ℚ), (-11942402574637/10000000000000 : ℚ)]
          pairSlope := ![(-85596637363/1226562500000 : ℚ), (1110979735929/588125000000000 : ℚ), (635726169023/292968750000 : ℚ)]
          pairLower := ![(-71/320 : ℚ), (-65/648 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(3/128 : ℚ), (3/28 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45681698839/10000000000000 : ℚ),(1142042471/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(336127756921/10000000000000 : ℚ),(168063878461/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171590247269/10000000000000 : ℚ),(17159024727/1000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(396972543/10000000000000 : ℚ),(775337/19531250000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-578804868569/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (10708014097/128000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(121696353161/78500000000000 : ℚ), (3699519672063/1882000000000000 : ℚ), (-12214767601253/10000000000000 : ℚ)]
          pairSlope := ![(-7940889701/122656250000 : ℚ), (404146673343/235250000000000 : ℚ), (171571143789/78125000000 : ℚ)]
          pairLower := ![(-71/320 : ℚ), (-65/648 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(3/128 : ℚ), (3/28 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1291975153/312500000000 : ℚ),(41343204897/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304204945937/10000000000000 : ℚ),(152102472969/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(159146839579/10000000000000 : ℚ),(7957341979/500000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(329045559/10000000000000 : ℚ),(8226139/250000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-2644272207143/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (25374418487451/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4926880403953/1590000000000000 : ℚ), (20715344867841/9410000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
          pairSlope := ![(-50438358659/1242187500000 : ℚ), (1110979735929/588125000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
          pairLower := ![(-119/640 : ℚ), (-65/648 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (3/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77772711973/10000000000000 : ℚ),(38886355987/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7342134979/156250000000 : ℚ),(469896638657/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26621399001/2500000000000 : ℚ),(21297119201/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-995168278521/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (9448573905969/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4496843008219/1590000000000000 : ℚ), (3699519672063/1882000000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
          pairSlope := ![(-46505947757/1242187500000 : ℚ), (404146673343/235250000000000 : ℚ), (2280860701567/898437500000 : ℚ)]
          pairLower := ![(-119/640 : ℚ), (-65/648 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (3/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4442715529/625000000000 : ℚ),(14216689693/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429480632089/10000000000000 : ℚ),(42948063209/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48947354007/5000000000000 : ℚ),(19578941603/2000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-897449205641/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (12850299606501/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(262965056822519/490115000000000000 : ℚ), (4952118175781/2365000000000000 : ℚ), (-1120561392908547/940000000000000 : ℚ)]
          pairSlope := ![(-249994895207679/3063218750000000 : ℚ), (-51029753620157/4730000000000000 : ℚ), (47748766507463/22031250000000 : ℚ)]
          pairLower := ![(-1177/5056 : ℚ), (-5/41 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(17/2592 : ℚ), (14/169 : ℚ), (2277/2432 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2639556487/1000000000000 : ℚ),(26395564871/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(237968511231/10000000000000 : ℚ),(929564497/39062500000 : ℚ)⟩]
          lowerPowers := ![⟨(1953517803/100000000000 : ℚ),(195351780301/10000000000000 : ℚ)⟩, ⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2549339/2000000000000 : ℚ),(1593337/1250000000000 : ℚ)⟩, ⟨(12001943939/10000000000000 : ℚ),(600097197/500000000000 : ℚ)⟩, ⟨(8371023132083/10000000000000 : ℚ),(2092755783021/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-331062179207/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (4690214961993/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(122194726918791/245057500000000000 : ℚ), (3321342096223/1773750000000000 : ℚ), (-573038466029491/470000000000000 : ℚ)]
          pairSlope := ![(-232425750831489/3063218750000000 : ℚ), (-139235008992157/14190000000000000 : ℚ), (8053790317803/3671875000000 : ℚ)]
          pairLower := ![(-1177/5056 : ℚ), (-5/41 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(17/2592 : ℚ), (14/169 : ℚ), (2277/2432 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23647298513/10000000000000 : ℚ),(11823649257/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213191589181/10000000000000 : ℚ),(106595794591/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22702613539/1250000000000 : ℚ),(181620908313/10000000000000 : ℚ)⟩, ⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(9913757/10000000000000 : ℚ),(4956879/5000000000000 : ℚ)⟩, ⟨(10596529717/10000000000000 : ℚ),(5298264859/5000000000000 : ℚ)⟩, ⟨(8343504702213/10000000000000 : ℚ),(4171752351107/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-1659026883859/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (18920205823653/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(345997424128013/141515000000000000 : ℚ), (4952118175781/2365000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
          pairSlope := ![(-400819406858919/7739101562500000 : ℚ), (-51029753620157/4730000000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
          pairLower := ![(-2009/10112 : ℚ), (-5/41 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(7/162 : ℚ), (14/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48794908347/10000000000000 : ℚ),(12198727087/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(350374181919/10000000000000 : ℚ),(2189838637/62500000000 : ℚ)⟩]
          lowerPowers := ![⟨(127346133879/10000000000000 : ℚ),(3183653347/250000000000 : ℚ)⟩, ⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(12001943939/10000000000000 : ℚ),(600097197/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-619005720841/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (1396937235683/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(63501756928427/28303000000000000 : ℚ), (3321342096223/1773750000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
          pairSlope := ![(-740308477434039/15478203125000000 : ℚ), (-139235008992157/14190000000000000 : ℚ), (2280860701567/898437500000 : ℚ)]
          pairLower := ![(-2009/10112 : ℚ), (-5/41 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(7/162 : ℚ), (14/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5526836793/1250000000000 : ℚ),(8842938869/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158742867691/5000000000000 : ℚ),(317485735383/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(58730393789/5000000000000 : ℚ),(117460787579/10000000000000 : ℚ)⟩, ⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(10596529717/10000000000000 : ℚ),(5298264859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-7/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-572150329233/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-1935756960021/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1629158863564207/19830000000000000 : ℚ), (-17948579231523/2495000000000000 : ℚ), (-197065940566131/275000000000000 : ℚ)]
        pairSlope := ![(-29395214169191/61968750000000 : ℚ), (-101974742606121/623750000000000 : ℚ), (1739297946843/1074218750000 : ℚ)]
        pairLower := ![(-161/320 : ℚ), (-53/168 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-527/2624 : ℚ), (-1/22 : ℚ), (169/192 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8413975429/5000000000000 : ℚ),(16827950859/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179236755557/10000000000000 : ℚ),(89618377779/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1565038132967/10000000000000 : ℚ),(195629766621/1250000000000 : ℚ)⟩, ⟨(27738936387/625000000000 : ℚ),(443822982193/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(26225049333/2000000000000 : ℚ),(65562623333/5000000000000 : ℚ)⟩, ⟨(2373880001/10000000000000 : ℚ),(1186940001/5000000000000 : ℚ)⟩, ⟨(7085667762029/10000000000000 : ℚ),(708566776203/1000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-209309759593/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-3503321245611/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-3185841660472603/39660000000000000 : ℚ), (-17002841957771/2495000000000000 : ℚ), (-249773057173/343750000000 : ℚ)]
        pairSlope := ![(-57038631977267/123937500000000 : ℚ), (-12038337707319/77968750000000 : ℚ), (2793622143/1718750000 : ℚ)]
        pairLower := ![(-161/320 : ℚ), (-53/168 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-527/2624 : ℚ), (-1/22 : ℚ), (169/192 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1868837139/1250000000000 : ℚ),(14950697113/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(398104687/25000000000 : ℚ),(159241874801/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1512198206723/10000000000000 : ℚ),(378049551681/2500000000000 : ℚ)⟩, ⟨(83789213201/2000000000000 : ℚ),(209473033003/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(15126507617/1250000000000 : ℚ),(121012060937/10000000000000 : ℚ)⟩, ⟨(2033937613/10000000000000 : ℚ),(1016968807/5000000000000 : ℚ)⟩, ⟨(7040606281239/10000000000000 : ℚ),(176015157031/250000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-51112711489/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-2115198691641/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3138554777569583/84030000000000000 : ℚ), (-17948579231523/2495000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
        pairSlope := ![(-21941809302427/65648437500000 : ℚ), (-101974742606121/623750000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
        pairLower := ![(-283/640 : ℚ), (-53/168 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-5/41 : ℚ), (-1/22 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751657521/5000000000000 : ℚ),(1503315043/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39170346141/10000000000000 : ℚ),(19585173071/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(69026755977/625000000000 : ℚ),(1104428095633/10000000000000 : ℚ)⟩, ⟨(27738936387/625000000000 : ℚ),(443822982193/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(2373880001/10000000000000 : ℚ),(1186940001/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-17880623919/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-732124128153/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1012255246728749/28010000000000000 : ℚ), (-17002841957771/2495000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
        pairSlope := ![(-7035477700157/21882812500000 : ℚ), (-12038337707319/77968750000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
        pairLower := ![(-283/640 : ℚ), (-53/168 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-5/41 : ℚ), (-1/22 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1277187421/10000000000000 : ℚ),(638593711/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33278369461/10000000000000 : ℚ),(16639184731/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(16566768183/156250000000 : ℚ),(1060273163713/10000000000000 : ℚ)⟩, ⟨(83789213201/2000000000000 : ℚ),(209473033003/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(2033937613/10000000000000 : ℚ),(1016968807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-85113991963/200000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (2916060482133/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-140220477565931/10857500000000000 : ℚ), (23915967071267/8610000000000000 : ℚ), (-2859240244334263/3230000000000000 : ℚ)]
        pairSlope := ![(-12947466495287/67859375000000 : ℚ), (-1827821235757/134531250000000 : ℚ), (11466424280241/6308593750000 : ℚ)]
        pairLower := ![(-211/640 : ℚ), (-47/344 : ℚ), (351/512 : ℚ)]
        pairUpper := ![(-91/1264 : ℚ), (1/11 : ℚ), (43/48 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2503352703/10000000000000 : ℚ),(19557443/78125000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54001120039/10000000000000 : ℚ),(1350028001/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(49989259043/1000000000000 : ℚ),(499892590431/10000000000000 : ℚ)⟩, ⟨(4634004183/1000000000000 : ℚ),(46340041831/10000000000000 : ℚ)⟩, ⟨(721656147387/2000000000000 : ℚ),(451035092117/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(8216647571/10000000000000 : ℚ),(2054161893/2500000000000 : ℚ)⟩, ⟨(7712758879/5000000000000 : ℚ),(15425517759/10000000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-30057720543/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (1018899648019/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-400331517296951/32572500000000000 : ℚ), (67202424397/26906250000000 : ℚ), (-153114182271221/170000000000000 : ℚ)]
        pairSlope := ![(-919776972473/5089453125000 : ℚ), (-1671315409159/134531250000000 : ℚ), (37982174238/20751953125 : ℚ)]
        pairLower := ![(-211/640 : ℚ), (-47/344 : ℚ), (351/512 : ℚ)]
        pairUpper := ![(-91/1264 : ℚ), (1/11 : ℚ), (43/48 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2146980037/10000000000000 : ℚ),(1073490019/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11578405091/2500000000000 : ℚ),(9262724073/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(472913621803/10000000000000 : ℚ),(118228405451/2500000000000 : ℚ)⟩, ⟨(41950137847/10000000000000 : ℚ),(5243767231/1250000000000 : ℚ)⟩, ⟨(354080636761/1000000000000 : ℚ),(3540806367611/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7203762323/10000000000000 : ℚ),(1800940581/2500000000000 : ℚ)⟩, ⟨(13682646783/10000000000000 : ℚ),(53447839/39062500000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-36154083729/200000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (1700876491983/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-12340313263681/1775000000000000 : ℚ), (14907781977011/6355000000000000 : ℚ), (-342149724370789/440000000000000 : ℚ)]
        pairSlope := ![(-8999629705427/55468750000000 : ℚ), (-12624137611071/397187500000000 : ℚ), (11569889373561/6875000000000 : ℚ)]
        pairLower := ![(-413/1312 : ℚ), (-55/336 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-29/656 : ℚ), (1/17 : ℚ), (167/192 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(531677701/5000000000000 : ℚ),(1063355403/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15748856407/5000000000000 : ℚ),(6299542563/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(441208412851/10000000000000 : ℚ),(110302103213/2500000000000 : ℚ)⟩, ⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2202085757/10000000000000 : ℚ),(1101042879/5000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-12566850517/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (584953940483/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-23374941626451/3550000000000000 : ℚ), (6758290486887/3177500000000000 : ℚ), (-347333261733431/440000000000000 : ℚ)]
        pairSlope := ![(-16996482707807/110937500000000 : ℚ), (-5785343899629/198593750000000 : ℚ), (11625309190251/6875000000000 : ℚ)]
        pairLower := ![(-413/1312 : ℚ), (-55/336 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-29/656 : ℚ), (1/17 : ℚ), (167/192 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(448816089/5000000000000 : ℚ),(897632179/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6647203869/2500000000000 : ℚ),(26588815477/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(416432480359/10000000000000 : ℚ),(10410812009/250000000000 : ℚ)⟩, ⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(58878801/312500000000 : ℚ),(1884121633/10000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (1/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-555474274331/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (9500194229337/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-197349964754219/37680000000000000 : ℚ), (10075780408449/5030000000000000 : ℚ), (-8353291729749911/6605000000000000 : ℚ)]
          pairSlope := ![(-151154421618031/1177500000000000 : ℚ), (-3185524341549/628750000000000 : ℚ), (115962213450741/51601562500000 : ℚ)]
          pairLower := ![(-113/416 : ℚ), (-25/228 : ℚ), (3685/4352 : ℚ)]
          pairUpper := ![(-107/2528 : ℚ), (1/11 : ℚ), (91/96 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3267495731/2000000000000 : ℚ),(15954569/9765625000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35185904553/2000000000000 : ℚ),(87964761383/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(296319208333/10000000000000 : ℚ),(148159604167/5000000000000 : ℚ)⟩, ⟨(6396669983/2500000000000 : ℚ),(25586679933/10000000000000 : ℚ)⟩, ⟨(3190738695161/5000000000000 : ℚ),(6381477390323/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1958114627/10000000000000 : ℚ),(489528657/2500000000000 : ℚ)⟩, ⟨(7712758879/5000000000000 : ℚ),(15425517759/10000000000000 : ℚ)⟩, ⟨(8655246281513/10000000000000 : ℚ),(4327623140757/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-203097877301/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (3436795736011/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-30937766376533/6280000000000000 : ℚ), (1123259604079/628750000000000 : ℚ), (-17105252405439683/13210000000000000 : ℚ)]
          pairSlope := ![(-23617026671537/196250000000000 : ℚ), (-578519012577/125750000000000 : ℚ), (58739619309003/25800781250000 : ℚ)]
          pairLower := ![(-113/416 : ℚ), (-25/228 : ℚ), (3685/4352 : ℚ)]
          pairUpper := ![(-107/2528 : ℚ), (1/11 : ℚ), (91/96 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7253495617/5000000000000 : ℚ),(2901398247/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39054497/2500000000 : ℚ),(156217988001/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(277625312467/10000000000000 : ℚ),(69406328117/2500000000000 : ℚ)⟩, ⟨(22909425293/10000000000000 : ℚ),(11454712647/5000000000000 : ℚ)⟩, ⟨(3164307418953/5000000000000 : ℚ),(6328614837907/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(334347779/2000000000000 : ℚ),(104483681/625000000000 : ℚ)⟩, ⟨(13682646783/10000000000000 : ℚ),(53447839/39062500000 : ℚ)⟩, ⟨(2158032330153/2500000000000 : ℚ),(8632129320613/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-430092320583/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (8086846660641/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-30307647617969/2918000000000000 : ℚ), (1558904756631/3320000000000000 : ℚ), (-19896583445291/13027343750000 : ℚ)]
            pairSlope := ![(-6085066823043/45593750000000 : ℚ), (-3162758079393/166000000000000 : ℚ), (32923927195291/13027343750000 : ℚ)]
            pairLower := ![(-203/832 : ℚ), (-25/228 : ℚ), (8037/8704 : ℚ)]
            pairUpper := ![(-7/79 : ℚ), (1/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12649774133/10000000000000 : ℚ),(6324887067/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149756419641/10000000000000 : ℚ),(74878209821/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(221771799979/10000000000000 : ℚ),(11088589999/500000000000 : ℚ)⟩, ⟨(6396669983/2500000000000 : ℚ),(25586679933/10000000000000 : ℚ)⟩, ⟨(2015824600069/2500000000000 : ℚ),(8063298400277/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1799208833/1250000000000 : ℚ),(2878734133/2000000000000 : ℚ)⟩, ⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-31302258139/16000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (582335131191/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-71367929019981/7295000000000000 : ℚ), (694491283329/1660000000000000 : ℚ), (-20441927665891/13027343750000 : ℚ)]
            pairSlope := ![(-28450510530273/227968750000000 : ℚ), (-7087319159283/415000000000000 : ℚ), (33469271415891/13027343750000 : ℚ)]
            pairLower := ![(-203/832 : ℚ), (-25/228 : ℚ), (8037/8704 : ℚ)]
            pairUpper := ![(-7/79 : ℚ), (1/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2235875581/2000000000000 : ℚ),(5589688953/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33087223363/2500000000000 : ℚ),(132348893453/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(103334409319/5000000000000 : ℚ),(206668818639/10000000000000 : ℚ)⟩, ⟨(22909425293/10000000000000 : ℚ),(11454712647/5000000000000 : ℚ)⟩, ⟨(2007804832119/2500000000000 : ℚ),(8031219328477/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2550205069/2000000000000 : ℚ),(6375512673/5000000000000 : ℚ)⟩, ⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-1891289902121/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (20547298456839/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3821409394853/6170312500000000 : ℚ), (3518400455133/6430000000000000 : ℚ), (-18733781975587/12177734375000 : ℚ)]
            pairSlope := ![(-76389649293763/1542578125000000 : ℚ), (2200071315717/200937500000000 : ℚ), (30911516350587/12177734375000 : ℚ)]
            pairLower := ![(-271/1664 : ℚ), (-17/456 : ℚ), (16161/17408 : ℚ)]
            pairUpper := ![(-1/79 : ℚ), (1/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5562617359/1000000000000 : ℚ),(55626173591/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190252763489/5000000000000 : ℚ),(380505526979/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2326768297/312500000000 : ℚ),(14891317101/2000000000000 : ℚ)⟩, ⟨(694987537/5000000000000 : ℚ),(55599003/400000000000 : ℚ)⟩, ⟨(2045418877197/2500000000000 : ℚ),(8181675508789/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(7712758879/5000000000000 : ℚ),(15425517759/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-141476116171/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (7603780318299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-55926766649943/98725000000000000 : ℚ), (96761325179/200937500000000 : ℚ), (-1924973758693/1217773437500 : ℚ)]
            pairSlope := ![(-8721435958001/192822265625000 : ℚ), (1959917945007/200937500000000 : ℚ), (3142747196193/1217773437500 : ℚ)]
            pairLower := ![(-271/1664 : ℚ), (-17/456 : ℚ), (16161/17408 : ℚ)]
            pairUpper := ![(-1/79 : ℚ), (1/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10105436869/2000000000000 : ℚ),(25263592173/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43203297263/1250000000000 : ℚ),(69125275621/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(67997651689/10000000000000 : ℚ),(6799765169/1000000000000 : ℚ)⟩, ⟨(1179183019/10000000000000 : ℚ),(58959151/500000000000 : ℚ)⟩, ⟨(8151325178709/10000000000000 : ℚ),(815132517871/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(13682646783/10000000000000 : ℚ),(53447839/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1812498601/1600000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (1080280877301/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-452397567900403/65590000000000000 : ℚ), (2519856395311/1370000000000000 : ℚ), (-4446973509307617/3554000000000000 : ℚ)]
          pairSlope := ![(-877162058929/6405273437500 : ℚ), (-218930001899/10703125000000 : ℚ), (7747855584433/3470703125000 : ℚ)]
          pairLower := ![(-353/1280 : ℚ), (-47/344 : ℚ), (863/1024 : ℚ)]
          pairUpper := ![(-39/736 : ℚ), (1/16 : ℚ), (257/272 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1665899449/2500000000000 : ℚ),(6663597797/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100026007157/10000000000000 : ℚ),(50013003579/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(154345791013/5000000000000 : ℚ),(308691582027/10000000000000 : ℚ)⟩, ⟨(4634004183/1000000000000 : ℚ),(46340041831/10000000000000 : ℚ)⟩, ⟨(6301141981029/10000000000000 : ℚ),(630114198103/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1795867721/5000000000000 : ℚ),(3591735443/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(4289961517637/5000000000000 : ℚ),(343196921411/400000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-81473543211/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (1921831935771/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-426342944861949/65590000000000000 : ℚ), (1131420151279/685000000000000 : ℚ), (-22760999379432927/17770000000000000 : ℚ)]
          pairSlope := ![(-3292855167333/25621093750000 : ℚ), (-1593894989921/85625000000000 : ℚ), (39238435255729/17353515625000 : ℚ)]
          pairLower := ![(-353/1280 : ℚ), (-47/344 : ℚ), (863/1024 : ℚ)]
          pairUpper := ![(-39/736 : ℚ), (1/16 : ℚ), (257/272 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5819538799/10000000000000 : ℚ),(14548847/25000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2183899927/250000000000 : ℚ),(87355997081/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(28943631701/1000000000000 : ℚ),(289436317011/10000000000000 : ℚ)⟩, ⟨(41950137847/10000000000000 : ℚ),(5243767231/1250000000000 : ℚ)⟩, ⟨(6247479035599/10000000000000 : ℚ),(15618697589/25000000000 : ℚ)⟩]
          upperPowers := ![⟨(775271267/2500000000000 : ℚ),(3101085069/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(534726392871/625000000000 : ℚ),(8555622285937/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-29564568949/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (4128043926789/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3830382945260207/303185000000000000 : ℚ), (-1977249071069/7090000000000000 : ℚ), (-299302745694/196533203125 : ℚ)]
            pairSlope := ![(-8571601485419/59215820312500 : ℚ), (-995871386541/27695312500000 : ℚ), (495835948819/196533203125 : ℚ)]
            pairLower := ![(-637/2560 : ℚ), (-47/344 : ℚ), (1887/2048 : ℚ)]
            pairUpper := ![(-131/1288 : ℚ), (-1/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2173865363/5000000000000 : ℚ),(4347730727/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76445257903/10000000000000 : ℚ),(4777828619/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(233845254453/10000000000000 : ℚ),(116922627227/5000000000000 : ℚ)⟩, ⟨(4634004183/1000000000000 : ℚ),(46340041831/10000000000000 : ℚ)⟩, ⟨(8016656204723/10000000000000 : ℚ),(2004164051181/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(20886211337/10000000000000 : ℚ),(10443105669/5000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-52739532871/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1457198902291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7233479806182097/606370000000000000 : ℚ), (-44794868239/177250000000000 : ℚ), (-614981130961/393066406250 : ℚ)]
            pairSlope := ![(-4015007137813/29607910156250 : ℚ), (-1803166257903/55390625000000 : ℚ), (1008047537211/393066406250 : ℚ)]
            pairLower := ![(-637/2560 : ℚ), (-47/344 : ℚ), (1887/2048 : ℚ)]
            pairUpper := ![(-131/1288 : ℚ), (-1/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3767109489/10000000000000 : ℚ),(376710949/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3311815687/500000000000 : ℚ),(66236313741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(109067042961/5000000000000 : ℚ),(218134085923/10000000000000 : ℚ)⟩, ⟨(41950137847/10000000000000 : ℚ),(5243767231/1250000000000 : ℚ)⟩, ⟨(7983904925577/10000000000000 : ℚ),(3991952462789/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9315312829/5000000000000 : ℚ),(18630625659/10000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-1121267154609/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (591368163903/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-788898903687163/587485000000000000 : ℚ), (5608878687/10000000000000 : ℚ), (-1127469101959/734863281250 : ℚ)]
            pairSlope := ![(-12832781436839/229486328125000 : ℚ), (0 : ℚ), (1862332383209/734863281250 : ℚ)]
            pairLower := ![(-857/5120 : ℚ), (-1/16 : ℚ), (3795/4096 : ℚ)]
            pairUpper := ![(-4/161 : ℚ), (1/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16489222861/5000000000000 : ℚ),(32978445723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136890778681/5000000000000 : ℚ),(273781557363/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100214217/12500000000 : ℚ),(80171373601/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(813766761679/1000000000000 : ℚ),(8137667616791/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(464656601/10000000000000 : ℚ),(232328301/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-415335945329/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (5418363912291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-362059015870933/293742500000000000 : ℚ), (4882812501/10000000000000 : ℚ), (-1158465892407/734863281250 : ℚ)]
            pairSlope := ![(-11741852056837/229486328125000 : ℚ), (0 : ℚ), (1893329173657/734863281250 : ℚ)]
            pairLower := ![(-857/5120 : ℚ), (-1/16 : ℚ), (3795/4096 : ℚ)]
            pairUpper := ![(-4/161 : ℚ), (1/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7416713309/2500000000000 : ℚ),(29666853237/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12314463437/500000000000 : ℚ),(246289268741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(916462883/125000000000 : ℚ),(73317030641/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(4053335413171/5000000000000 : ℚ),(8106670826343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(386272523/10000000000000 : ℚ),(96568131/2500000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-450545790241/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (8326901003031/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9970720105211/10717500000000000 : ℚ), (21268906377719/11395000000000000 : ℚ), (-261732952124381/220000000000000 : ℚ)]
          pairSlope := ![(-63154771012067/669843750000000 : ℚ), (-67331159877681/2848750000000000 : ℚ), (3720070624767/1718750000000 : ℚ)]
          pairLower := ![(-109/448 : ℚ), (-95/664 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-13/1312 : ℚ), (1/17 : ℚ), (359/384 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1325134677/1000000000000 : ℚ),(13251346771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77100935213/5000000000000 : ℚ),(154201870427/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(110045151077/5000000000000 : ℚ),(44018060431/2000000000000 : ℚ)⟩, ⟨(13120184089/2500000000000 : ℚ),(52480736357/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(38835213/10000000000000 : ℚ),(19417607/5000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(260561788787/312500000000 : ℚ),(1667595448237/2000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-164095463011/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (3000687998693/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6197579466611/7145000000000000 : ℚ), (1914681224309/1139500000000000 : ℚ), (-535364301504067/440000000000000 : ℚ)]
          pairSlope := ![(-4903923405171/55820312500000 : ℚ), (-12271669369853/569750000000000 : ℚ), (7529268679563/3437500000000 : ℚ)]
          pairLower := ![(-109/448 : ℚ), (-95/664 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-13/1312 : ℚ), (1/17 : ℚ), (359/384 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11721104499/10000000000000 : ℚ),(23442209/20000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136394909031/10000000000000 : ℚ),(17049363629/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(205072927333/10000000000000 : ℚ),(102536463667/5000000000000 : ℚ)⟩, ⟨(23809358847/5000000000000 : ℚ),(9523743539/2000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(30833737/10000000000000 : ℚ),(15416869/5000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(1038744840389/1250000000000 : ℚ),(8309958723113/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-944057480177/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (13266547076043/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(9825336934207/6175000000000000 : ℚ), (21268906377719/11395000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
          pairSlope := ![(-6119482800583/96484375000000 : ℚ), (-67331159877681/2848750000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
          pairLower := ![(-27/128 : ℚ), (-95/664 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(1/41 : ℚ), (1/17 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13883198237/5000000000000 : ℚ),(1110655859/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30709599713/1250000000000 : ℚ),(49135359541/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18712217559/1250000000000 : ℚ),(149697740473/10000000000000 : ℚ)⟩, ⟨(13120184089/2500000000000 : ℚ),(52480736357/10000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-13943291811/3200000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (969336548587/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(18133340337387/12350000000000000 : ℚ), (1914681224309/1139500000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
          pairSlope := ![(-1415773977871/24121093750000 : ℚ), (-12271669369853/569750000000000 : ℚ), (2280860701567/898437500000 : ℚ)]
          pairLower := ![(-27/128 : ℚ), (-95/664 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(1/41 : ℚ), (1/17 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199189883/80000000000 : ℚ),(1556170961/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110151880521/5000000000000 : ℚ),(220303761043/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(34622860313/2500000000000 : ℚ),(138491441253/10000000000000 : ℚ)⟩, ⟨(23809358847/5000000000000 : ℚ),(9523743539/2000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-35639556689/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (4643500727691/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-680636879743657/247685000000000000 : ℚ), (2267743012711/1586250000000000 : ℚ), (-486680070474133/410000000000000 : ℚ)]
          pairSlope := ![(-834354398572947/7740156250000000 : ℚ), (-1235326337483/33046875000000 : ℚ), (1730607635601/800781250000 : ℚ)]
          pairLower := ![(-665/2624 : ℚ), (-55/336 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-69/2656 : ℚ), (2/57 : ℚ), (2031/2176 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1310277819/2500000000000 : ℚ),(5241111277/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10748844277/1250000000000 : ℚ),(85990754217/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15356636937/625000000000 : ℚ),(245706190993/10000000000000 : ℚ)⟩, ⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(524175543/10000000000000 : ℚ),(65521943/1250000000000 : ℚ)⟩, ⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(4150570468839/5000000000000 : ℚ),(8301140937679/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-63796961897/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (1644837580771/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1273886730838071/495370000000000000 : ℚ), (2061111453949/1586250000000000 : ℚ), (-497720397053873/410000000000000 : ℚ)]
          pairSlope := ![(-779190025222853/7740156250000000 : ℚ), (-56488986127/1652343750000 : ℚ), (21015105697547/9609375000000 : ℚ)]
          pairLower := ![(-665/2624 : ℚ), (-55/336 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-69/2656 : ℚ), (2/57 : ℚ), (2031/2176 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(569615731/1250000000000 : ℚ),(4556925849/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3738267229/500000000000 : ℚ),(74765344581/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(229408227901/10000000000000 : ℚ),(114704113951/5000000000000 : ℚ)⟩, ⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1746899/40000000000 : ℚ),(436724751/10000000000000 : ℚ)⟩, ⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(8272567872773/10000000000000 : ℚ),(4136283936387/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-134497182653/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (3889659935133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-45701402744833/6855000000000000 : ℚ), (-16513011669121/8070000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
            pairSlope := ![(-80814375800477/749765625000000 : ℚ), (-9854697339361/168125000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
            pairLower := ![(-1169/5248 : ℚ), (-55/336 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-91/1328 : ℚ), (-17/456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61809367/156250000000 : ℚ),(3955799489/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72030739539/10000000000000 : ℚ),(3601536977/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86713327761/5000000000000 : ℚ),(173426655523/10000000000000 : ℚ)⟩, ⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7190795809/10000000000000 : ℚ),(719079581/1000000000000 : ℚ)⟩, ⟨(694987537/5000000000000 : ℚ),(55599003/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-47901391073/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1370649381167/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-99805102786493/15995000000000000 : ℚ), (-3794747903621/2017500000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
            pairSlope := ![(-175359956938409/1749453125000000 : ℚ), (-2253538631771/42031250000000 : ℚ), (2280860701567/898437500000 : ℚ)]
            pairLower := ![(-1169/5248 : ℚ), (-55/336 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-91/1328 : ℚ), (-17/456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855381983/2500000000000 : ℚ),(3421527933/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31151122299/5000000000000 : ℚ),(62302244599/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80440893801/5000000000000 : ℚ),(160881787603/10000000000000 : ℚ)⟩, ⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6288819393/10000000000000 : ℚ),(3144409697/5000000000000 : ℚ)⟩, ⟨(1179183019/10000000000000 : ℚ),(58959151/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-1076018858993/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (14405700058551/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(276341274111881/1298310000000000000 : ℚ), (190333446679/392250000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-178337033810393/5071523437500000 : ℚ), (-1710522701419/163437500000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-1501/10496 : ℚ), (-59/672 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(1/166 : ℚ), (2/57 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15823806749/5000000000000 : ℚ),(31647613499/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133386111653/5000000000000 : ℚ),(266772223307/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52415960633/10000000000000 : ℚ),(26207980317/5000000000000 : ℚ)⟩, ⟨(7020586563/5000000000000 : ℚ),(14041173127/10000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5066151/5000000000000 : ℚ),(10132303/10000000000000 : ℚ)⟩, ⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-398271307319/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (5275617582147/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(417610789133/2163850000000000 : ℚ), (836110154209/1961250000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-53938693778927/1690507812500000 : ℚ), (-304169398813/32687500000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-1501/10496 : ℚ), (-59/672 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(1/166 : ℚ), (2/57 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28447950521/10000000000000 : ℚ),(14223975261/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59950199797/2500000000000 : ℚ),(239800799189/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4755885531/1000000000000 : ℚ),(47558855311/10000000000000 : ℚ)⟩, ⟨(3108261433/2500000000000 : ℚ),(12433045733/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7846983/10000000000000 : ℚ),(980873/1250000000000 : ℚ)⟩, ⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![7/8,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,0,-5/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1/2,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,-5/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1/2,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart011
end

section
namespace HlawkaHalfFarEta12CoverPart019
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ)) 0 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 0 (1/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-53431885964513/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (168412381811577/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1876694139127/165000000000000 : ℚ), (-2205700355459449/3152500000000000 : ℚ), (-403012740810193/922500000000000 : ℚ)]
            pairSlope := ![(-6346914481/128906250000 : ℚ), (77245909112937/49257812500000 : ℚ), (17203758774763/14414062500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (42/67 : ℚ), (31/64 : ℚ)]
            pairUpper := ![(35/256 : ℚ), (79/96 : ℚ), (1051/1408 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785763028889/5000000000000 : ℚ),(1571526057779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124749912453/400000000000 : ℚ),(1559373905663/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩, ⟨(181618530169/400000000000 : ℚ),(2270231627113/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-21260167833097/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (66300988798737/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(10423701156643/990000000000000 : ℚ), (-343768315951267/485000000000000 : ℚ), (-809973677752187/1845000000000000 : ℚ)]
            pairSlope := ![(-178943982599/3867187500000 : ℚ), (9532265980659/6062500000000 : ℚ), (34235635529051/28828125000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (42/67 : ℚ), (31/64 : ℚ)]
            pairUpper := ![(35/256 : ℚ), (79/96 : ℚ), (1051/1408 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189822927081/1250000000000 : ℚ),(1518583416649/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3013681309033/10000000000000 : ℚ),(1506840654517/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩, ⟨(1118639568273/2500000000000 : ℚ),(4474558273093/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-15941071910547/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (216636940247769/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3011462105243/450000000000000 : ℚ), (-4541730592522773/5510000000000000 : ℚ), (-3709757997080857/6462000000000000 : ℚ)]
            pairSlope := ![(344882820541/3515625000000 : ℚ), (74468122468083/43046875000000 : ℚ), (35267148747391/25242187500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (183/268 : ℚ), (719/1280 : ℚ)]
            pairUpper := ![(37/128 : ℚ), (41/48 : ℚ), (557/704 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2344275280961/10000000000000 : ℚ),(1172137640481/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4011795189773/10000000000000 : ℚ),(2005897594887/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(178494156451/500000000000 : ℚ),(3569883129021/10000000000000 : ℚ)⟩, ⟨(2107177333323/10000000000000 : ℚ),(526794333331/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩, ⟨(664160220613/1250000000000 : ℚ),(1062656352981/2000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-31949946598833/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (17184026055977/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2815886694329/450000000000000 : ℚ), (-1153594123924651/1377500000000000 : ℚ), (-6242271254959759/10770000000000000 : ℚ)]
            pairSlope := ![(324520016473/3515625000000 : ℚ), (299496268733931/172187500000000 : ℚ), (11748526759013/8414062500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (183/268 : ℚ), (719/1280 : ℚ)]
            pairUpper := ![(37/128 : ℚ), (41/48 : ℚ), (557/704 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(570534760693/2500000000000 : ℚ),(2282139042773/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3905460467267/10000000000000 : ℚ),(976365116817/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3502432814547/10000000000000 : ℚ),(875608203637/2500000000000 : ℚ)⟩, ⟨(2047279001643/10000000000000 : ℚ),(511819750411/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩, ⟨(656427832899/1250000000000 : ℚ),(5251422663193/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-34389451681609/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (127608172415001/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(21744289049413/1775000000000000 : ℚ), (-1024044419341371/1670000000000000 : ℚ), (-1148146046143977/4210000000000000 : ℚ)]
            pairSlope := ![(-634161331251/13867187500000 : ℚ), (473340332331/326171875000 : ℚ), (7531832886963/8222656250000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/12 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(131/896 : ℚ), (205/256 : ℚ), (949/1408 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(505727230611/5000000000000 : ℚ),(1011454461223/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2363114303981/10000000000000 : ℚ),(1181557151991/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(55641761731/10000000000000 : ℚ),(13910440433/2500000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(344660572907/1000000000000 : ℚ),(3446605729071/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-13572112479489/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (1993152282979/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(40268503563011/3550000000000000 : ℚ), (-129379506682709/208750000000000 : ℚ), (-57237258641357/210500000000000 : ℚ)]
            pairSlope := ![(-1193004842967/27734375000000 : ℚ), (1894205700021/1304687500000 : ℚ), (595187869309/657812500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/12 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(131/896 : ℚ), (205/256 : ℚ), (949/1408 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242359151419/2500000000000 : ℚ),(969436605677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141559111007/625000000000 : ℚ),(2264945776113/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(50541605839/10000000000000 : ℚ),(631770073/125000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(3379284711209/10000000000000 : ℚ),(337928471121/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-58401815183781/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (178112333141019/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(322641246909/46000000000000 : ℚ), (-542801319630497/730000000000000 : ℚ), (-15061555174477/37000000000000 : ℚ)]
            pairSlope := ![(185525253093/1796875000000 : ℚ), (9278319733221/5703125000000 : ℚ), (6615008859481/5781250000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (31/48 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (107/128 : ℚ), (515/704 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85885022329/500000000000 : ℚ),(1717700446581/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6442141679/19531250000 : ℚ),(3298376539649/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩, ⟨(2149826159017/5000000000000 : ℚ),(859930463607/2000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-23275971889951/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (70235272769409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1510646871743/230000000000000 : ℚ), (-22019349560707/29200000000000 : ℚ), (-4085535273227/10000000000000 : ℚ)]
            pairSlope := ![(69917109211/718750000000 : ℚ), (4656302788707/2851562500000 : ℚ), (888383929939/781250000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (31/48 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (107/128 : ℚ), (515/704 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1662569420709/10000000000000 : ℚ),(166256942071/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3192512398609/10000000000000 : ℚ),(319251239861/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩, ⟨(4232968798019/10000000000000 : ℚ),(211648439901/500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-82851012032863/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (221981494701951/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1908522670213/188281250000000 : ℚ), (-2205700355459449/3152500000000000 : ℚ), (-2112534060595793/3065000000000000 : ℚ)]
            pairSlope := ![(5948329949693/47070312500000 : ℚ), (77245909112937/49257812500000 : ℚ), (7468049068909/4789062500000 : ℚ)]
            pairLower := ![(-27/368 : ℚ), (42/67 : ℚ), (157/256 : ℚ)]
            pairUpper := ![(43/128 : ℚ), (79/96 : ℚ), (585/704 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2436794471553/10000000000000 : ℚ),(1218397235777/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055384210203/5000000000000 : ℚ),(4110768420407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8647549423/10000000000000 : ℚ),(540471839/625000000000 : ℚ)⟩, ⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(1335522347391/5000000000000 : ℚ),(2671044694783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩, ⟨(6065612453377/10000000000000 : ℚ),(3032806226689/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-33234697547447/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (17620591478809/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(115068665967367/12050000000000000 : ℚ), (-343768315951267/485000000000000 : ℚ), (-855895279710071/1226000000000000 : ℚ)]
            pairSlope := ![(2819742808959/23535156250000 : ℚ), (9532265980659/6062500000000 : ℚ), (37434933008121/23945312500000 : ℚ)]
            pairLower := ![(-27/368 : ℚ), (42/67 : ℚ), (157/256 : ℚ)]
            pairUpper := ![(43/128 : ℚ), (79/96 : ℚ), (585/704 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2373906967673/10000000000000 : ℚ),(1186953483837/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4004679881547/10000000000000 : ℚ),(1001169970387/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(758872561/1000000000000 : ℚ),(7588725611/10000000000000 : ℚ)⟩, ⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(2606538472633/10000000000000 : ℚ),(1303269236317/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩, ⟨(1502428550161/2500000000000 : ℚ),(1201942840129/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-110191041693823/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (265641202955691/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-142868337294431/5380000000000000 : ℚ), (-4541730592522773/5510000000000000 : ℚ), (-1358653605290621/1667656250000000 : ℚ)]
            pairSlope := ![(26812824346731/84062500000000 : ℚ), (74468122468083/43046875000000 : ℚ), (35886093700303/20845703125000 : ℚ)]
            pairLower := ![(129/1472 : ℚ), (183/268 : ℚ), (3437/5120 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (41/48 : ℚ), (303/352 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3240912990993/10000000000000 : ℚ),(1620456495497/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(614910192027/1250000000000 : ℚ),(4919281536217/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6985719369/5000000000000 : ℚ),(13971438739/10000000000000 : ℚ)⟩, ⟨(178494156451/500000000000 : ℚ),(3569883129021/10000000000000 : ℚ)⟩, ⟨(1704613197289/5000000000000 : ℚ),(3409226394579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩, ⟨(6671598549151/10000000000000 : ℚ),(208487454661/312500000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-44435870455533/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (105989451320621/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2760611231449/107600000000000 : ℚ), (-1153594123924651/1377500000000000 : ℚ), (-22082869574921723/26682500000000000 : ℚ)]
            pairSlope := ![(12898338154587/42031250000000 : ℚ), (299496268733931/172187500000000 : ℚ), (7215607994793/4169140625000 : ℚ)]
            pairLower := ![(129/1472 : ℚ), (183/268 : ℚ), (3437/5120 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (41/48 : ℚ), (303/352 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1586995373411/5000000000000 : ℚ),(3173990746823/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(963540466551/2000000000000 : ℚ),(1204425583189/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12370157403/10000000000000 : ℚ),(3092539351/2500000000000 : ℚ)⟩, ⟨(3502432814547/10000000000000 : ℚ),(875608203637/2500000000000 : ℚ)⟩, ⟨(167098028159/500000000000 : ℚ),(3341960563181/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩, ⟨(1324356475799/2000000000000 : ℚ),(1655445594749/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-63953334176769/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (37718515760859/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(836916617967077/97430000000000000 : ℚ), (-1024044419341371/1670000000000000 : ℚ), (-93114521273723/177000000000000 : ℚ)]
            pairSlope := ![(112400643449143/761171875000000 : ℚ), (473340332331/326171875000 : ℚ), (36822918602459/27656250000000 : ℚ)]
            pairLower := ![(-47/848 : ℚ), (7/12 : ℚ), (17/32 : ℚ)]
            pairUpper := ![(159/448 : ℚ), (205/256 : ℚ), (551/704 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(940490208481/5000000000000 : ℚ),(1880980416963/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1746227581521/5000000000000 : ℚ),(3492455163043/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2027521273/5000000000000 : ℚ),(4055042547/10000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(152497107603/2500000000000 : ℚ),(609988430413/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(645019954407/1250000000000 : ℚ),(5160159635257/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-25531420679881/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (74493124729749/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(98974449253829/12178750000000000 : ℚ), (-129379506682709/208750000000000 : ℚ), (-312912160730657/590000000000000 : ℚ)]
            pairSlope := ![(26697609357797/190292968750000 : ℚ), (1894205700021/1304687500000 : ℚ), (12250809186319/9218750000000 : ℚ)]
            pairLower := ![(-47/848 : ℚ), (7/12 : ℚ), (17/32 : ℚ)]
            pairUpper := ![(159/448 : ℚ), (205/256 : ℚ), (551/704 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227959113213/1250000000000 : ℚ),(364734581141/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3386051124079/10000000000000 : ℚ),(42325639051/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3508976951/10000000000000 : ℚ),(438622119/1250000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(579198666607/10000000000000 : ℚ),(36199916663/625000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(5097322178157/10000000000000 : ℚ),(2548661089079/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-90866286910023/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (235270808542521/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-41693710534169/1241000000000000 : ℚ), (-542801319630497/730000000000000 : ℚ), (-255284213515643/386250000000000 : ℚ)]
            pairSlope := ![(67377975694469/193906250000000 : ℚ), (9278319733221/5703125000000 : ℚ), (1467913325153/965625000000 : ℚ)]
            pairLower := ![(349/3392 : ℚ), (31/48 : ℚ), (77/128 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (107/128 : ℚ), (289/352 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2672537850293/10000000000000 : ℚ),(1336268925147/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4356866824861/10000000000000 : ℚ),(2178433412431/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10773774453/5000000000000 : ℚ),(21547548907/10000000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩, ⟨(5871634100483/10000000000000 : ℚ),(1467908525121/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-36512315827327/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (93537217154513/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-403845828976483/12410000000000000 : ℚ), (-22019349560707/29200000000000 : ℚ), (-1033509541976983/1545000000000000 : ℚ)]
            pairSlope := ![(64953443240919/193906250000000 : ℚ), (4656302788707/2851562500000 : ℚ), (1470556193359/965625000000 : ℚ)]
            pairLower := ![(349/3392 : ℚ), (31/48 : ℚ), (77/128 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (107/128 : ℚ), (289/352 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2608022559093/10000000000000 : ℚ),(1304011279547/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4251691688841/10000000000000 : ℚ),(2125845844421/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19231641483/10000000000000 : ℚ),(4807910371/2500000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩, ⟨(232560918677/400000000000 : ℚ),(2907011483463/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-29386842246903/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (115582532817573/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1648356326441/175000000000000 : ℚ), (-92425236214733/246000000000000 : ℚ), (-2931094899205437/9370000000000000 : ℚ)]
          pairSlope := ![(-624045290031/10937500000000 : ℚ), (20939137570517/19218750000000 : ℚ), (3744024572013/3660156250000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (29/64 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (211/296 : ℚ), (1897/2560 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864318889613/10000000000000 : ℚ),(432159444807/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2140417274399/10000000000000 : ℚ),(2675521593/12500000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(200467979777/500000000000 : ℚ),(4009359595541/10000000000000 : ℚ)⟩, ⟨(4451781978551/10000000000000 : ℚ),(556472747319/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-92512582627/640000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (45001802155343/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3051255930811/350000000000000 : ℚ), (-2315710654237387/6150000000000000 : ℚ), (-146588954891897/468500000000000 : ℚ)]
          pairSlope := ![(-585340561053/10937500000000 : ℚ), (103899965298473/96093750000000 : ℚ), (231979793546/228759765625 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (29/64 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (211/296 : ℚ), (1897/2560 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33040208081/400000000000 : ℚ),(413002601013/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1022768230803/5000000000000 : ℚ),(2045536461607/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(394207194977/1000000000000 : ℚ),(3942071949771/10000000000000 : ℚ)⟩, ⟨(877112400399/2000000000000 : ℚ),(1096390500499/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-50884913343383/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (163312208385849/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(349057454107/31000000000000 : ℚ), (-92425236214733/246000000000000 : ℚ), (-177827038971/312500000000 : ℚ)]
          pairSlope := ![(1637354124237/19375000000000 : ℚ), (20939137570517/19218750000000 : ℚ), (11033951217/7812500000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (29/64 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(7/24 : ℚ), (211/296 : ℚ), (1059/1280 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1496615098333/10000000000000 : ℚ),(748307549167/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3024300155293/10000000000000 : ℚ),(1512150077647/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23215082631/10000000000000 : ℚ),(2901885329/1250000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩, ⟨(200467979777/500000000000 : ℚ),(4009359595541/10000000000000 : ℚ)⟩, ⟨(599448909173/1000000000000 : ℚ),(5994489091731/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-4045688258687/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (64235015626221/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6514925070089/620000000000000 : ℚ), (-2315710654237387/6150000000000000 : ℚ), (-2177997666569171/3790000000000000 : ℚ)]
          pairSlope := ![(6179152482321/77500000000000 : ℚ), (103899965298473/96093750000000 : ℚ), (2090878372203/1480468750000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (29/64 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(7/24 : ℚ), (211/296 : ℚ), (1059/1280 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288977732763/2000000000000 : ℚ),(180611082977/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(583954687511/2000000000000 : ℚ),(729943359389/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2074857147/1000000000000 : ℚ),(20748571471/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩, ⟨(394207194977/1000000000000 : ℚ),(3942071949771/10000000000000 : ℚ)⟩, ⟨(1484487286119/2500000000000 : ℚ),(5937949144477/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (3/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-71825775452579/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (202893773508081/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(22882124847943/1950000000000000 : ℚ), (-1570905730613119/2790000000000000 : ℚ), (-73497026527553/115400000000000 : ℚ)]
          pairSlope := ![(10894196751989/60937500000000 : ℚ), (95525980075619/69750000000000 : ℚ), (2728033508391/1803125000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (23/40 : ℚ), (107/192 : ℚ)]
          pairUpper := ![(337/848 : ℚ), (113/148 : ℚ), (549/640 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2112522807427/10000000000000 : ℚ),(528130701857/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3757292102001/10000000000000 : ℚ),(1878646051001/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2244415093641/10000000000000 : ℚ),(1122207546821/5000000000000 : ℚ)⟩, ⟨(2062637371899/10000000000000 : ℚ),(20626373719/100000000000 : ℚ)⟩]
          upperPowers := ![⟨(413906203569/5000000000000 : ℚ),(827812407139/10000000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(1652339971471/2500000000000 : ℚ),(1321871977177/2000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-28735963571907/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (80314500512059/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(580549504663/52000000000000 : ℚ), (-792540315502099/1395000000000000 : ℚ), (-464837491654213/721250000000000 : ℚ)]
          pairSlope := ![(2775794398289/16250000000000 : ℚ), (19079858119997/13950000000000 : ℚ), (341674311747/225390625000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (23/40 : ℚ), (107/192 : ℚ)]
          pairUpper := ![(337/848 : ℚ), (113/148 : ℚ), (549/640 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2052568826563/10000000000000 : ℚ),(513142206641/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456332389273/1250000000000 : ℚ),(730131822837/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1091582531891/5000000000000 : ℚ),(2183165063783/10000000000000 : ℚ)⟩, ⟨(2003212445447/10000000000000 : ℚ),(250401555681/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(158097000139/2000000000000 : ℚ),(98810625087/1250000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(6558869935407/10000000000000 : ℚ),(409929370963/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-56676484601837/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (34956186213987/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2934137889297/230000000000000 : ℚ), (-17106335904112543/34930000000000000 : ℚ), (-107477433784849/224500000000000 : ℚ)]
          pairSlope := ![(350641709937/1796875000000 : ℚ), (86001126609339/68222656250000 : ℚ), (2275024495599/1753906250000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (137/256 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(5/12 : ℚ), (99/134 : ℚ), (1049/1280 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208369428683/1250000000000 : ℚ),(333391085893/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1618341954351/5000000000000 : ℚ),(3236683908703/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(470326719259/5000000000000 : ℚ),(940653438519/10000000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(5842879100377/10000000000000 : ℚ),(2921439550189/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-22575803098153/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (68883333269421/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(111950169669/9200000000000 : ℚ), (-215230768419027/436625000000000 : ℚ), (-2165252534305657/4490000000000000 : ℚ)]
          pairSlope := ![(1343224777101/7187500000000 : ℚ), (171369940313127/136445312500000 : ℚ), (1135063959951/876953125000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (137/256 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(5/12 : ℚ), (99/134 : ℚ), (1049/1280 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201569670519/1250000000000 : ℚ),(1612557364153/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(626212120631/2000000000000 : ℚ),(782765150789/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(450182998617/5000000000000 : ℚ),(180073199447/2000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(578502414621/1000000000000 : ℚ),(5785024146211/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 0 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (5/16 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 0 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-112910853207071/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (53950172076099/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-646976980361/16875000000000 : ℚ), (-9062449079198317/9430000000000000 : ℚ), (-6600401876461/9000000000000 : ℚ)]
            pairSlope := ![(35424030997/105468750000 : ℚ), (559465476583461/294687500000000 : ℚ), (28383380477/17578125000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (99/134 : ℚ), (409/640 : ℚ)]
            pairUpper := ![(113/256 : ℚ), (85/96 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664181489453/2000000000000 : ℚ),(1660453723633/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2497693151671/5000000000000 : ℚ),(4995386303343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(23881246361/80000000000 : ℚ),(1492577897563/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-45553231672071/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (107677792676971/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10017459504529/270000000000000 : ℚ), (-23081753082903/23575000000000 : ℚ), (-312308307302203/420000000000000 : ℚ)]
            pairSlope := ![(21297543833/65917968750 : ℚ), (282010393281093/147343750000000 : ℚ), (1063347557527/656250000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (99/134 : ℚ), (409/640 : ℚ)]
            pairUpper := ![(113/256 : ℚ), (85/96 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3253802262289/10000000000000 : ℚ),(325380226229/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61180564021/125000000000 : ℚ),(4894445121681/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(2919067707769/10000000000000 : ℚ),(291906770777/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-142611514181361/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (312477811430697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-24303385196809/189400000000000 : ℚ), (-9062449079198317/9430000000000000 : ℚ), (-1966717824433777/2065000000000000 : ℚ)]
            pairSlope := ![(22562812787613/36992187500000 : ℚ), (559465476583461/294687500000000 : ℚ), (762529087421/403320312500 : ℚ)]
            pairLower := ![(183/736 : ℚ), (99/134 : ℚ), (1867/2560 : ℚ)]
            pairUpper := ![(73/128 : ℚ), (85/96 : ℚ), (57/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83889125989/200000000000 : ℚ),(4194456299451/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1157325227521/2000000000000 : ℚ),(2893313068803/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(233371513921/10000000000000 : ℚ),(116685756961/5000000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(4264241104097/10000000000000 : ℚ),(2132120552049/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-2311405878601/3200000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (125273905675589/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-299253494005031/2367500000000000 : ℚ), (-23081753082903/23575000000000 : ℚ), (-801365368578967/826000000000000 : ℚ)]
            pairSlope := ![(44088383378343/73984375000000 : ℚ), (282010393281093/147343750000000 : ℚ), (3074654222699/1613281250000 : ℚ)]
            pairLower := ![(183/736 : ℚ), (99/134 : ℚ), (1867/2560 : ℚ)]
            pairUpper := ![(73/128 : ℚ), (85/96 : ℚ), (57/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1651004199/4000000000 : ℚ),(4127510497501/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5694268439799/10000000000000 : ℚ),(28471342199/50000000000 : ℚ)⟩]
            lowerPowers := ![⟨(217683999103/10000000000000 : ℚ),(1700656243/78125000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(839492780089/2000000000000 : ℚ),(2098731950223/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-93276516596609/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (239180980858497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22148859293179/624375000000000 : ℚ), (-585569067907081/810000000000000 : ℚ), (-2189772994147519/3026000000000000 : ℚ)]
            pairSlope := ![(12212246978801/39023437500000 : ℚ), (32257823753651/20250000000000 : ℚ), (9464860090533/5910156250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (13/20 : ℚ), (61/96 : ℚ)]
            pairUpper := ![(1423/3392 : ℚ), (241/296 : ℚ), (2131/2560 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1371713479361/5000000000000 : ℚ),(2743426958723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885855484661/2000000000000 : ℚ),(2214638711653/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(734849214011/2500000000000 : ℚ),(587879371209/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(958125618499/10000000000000 : ℚ),(1916251237/20000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(1218870043911/2000000000000 : ℚ),(1523587554889/2500000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-7499796153169/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (3805516250657/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12675430813191/370000000000000 : ℚ), (-1780481292894463/2430000000000000 : ℚ), (-11098648955557953/15130000000000000 : ℚ)]
            pairSlope := ![(1736348614171/5781250000000 : ℚ), (12133184364121/7593750000000 : ℚ), (1899129589497/1182031250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (13/20 : ℚ), (61/96 : ℚ)]
            pairUpper := ![(1423/3392 : ℚ), (241/296 : ℚ), (2131/2560 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(267849862613/1000000000000 : ℚ),(2678498626131/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4324450284837/10000000000000 : ℚ),(2162225142419/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(1436749847659/5000000000000 : ℚ),(2873499695319/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(917402470609/10000000000000 : ℚ),(91740247061/1000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(6038715677813/10000000000000 : ℚ),(3019357838907/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-117445247324141/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (276521785613829/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47680932946439/470000000000000 : ℚ), (-585569067907081/810000000000000 : ℚ), (-325768544533943/345000000000000 : ℚ)]
            pairSlope := ![(18249735686429/34515625000000 : ℚ), (32257823753651/20250000000000 : ℚ), (3041292373867/1617187500000 : ℚ)]
            pairLower := ![(47/208 : ℚ), (13/20 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(893/1696 : ℚ), (241/296 : ℚ), (1137/1280 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86356799503/250000000000 : ℚ),(3454271980121/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5120773807663/10000000000000 : ℚ),(320048362979/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(884747112541/5000000000000 : ℚ),(1769494225083/10000000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(3631251598751/5000000000000 : ℚ),(7262503197503/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-47417168021507/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (22092217800279/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-70156835172751/705000000000000 : ℚ), (-1780481292894463/2430000000000000 : ℚ), (-9617242807497/10000000000000 : ℚ)]
            pairSlope := ![(1065404262830713/2070937500000000 : ℚ), (12133184364121/7593750000000 : ℚ), (44424419159/23437500000 : ℚ)]
            pairLower := ![(47/208 : ℚ), (13/20 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(893/1696 : ℚ), (241/296 : ℚ), (1137/1280 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3386940572963/10000000000000 : ℚ),(846735143241/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1255239647743/2500000000000 : ℚ),(5020958590973/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(428410827829/2500000000000 : ℚ),(1713643311317/10000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(7219612053763/10000000000000 : ℚ),(1804903013441/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-90913164877863/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (235347223383513/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1414610396237/36125000000000 : ℚ), (-138879623210873/156250000000000 : ℚ), (-2864758412467/5000000000000 : ℚ)]
            pairSlope := ![(3865684357969/11289062500000 : ℚ), (8843945011533/4882812500000 : ℚ), (13619125731/9765625000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (17/24 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(401/896 : ℚ), (223/256 : ℚ), (101/128 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2673916614053/10000000000000 : ℚ),(1336958307027/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4358281914509/10000000000000 : ℚ),(435828191451/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(228185569273/2000000000000 : ℚ),(570463923183/5000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(5274736765713/10000000000000 : ℚ),(2637368382857/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-36531501471189/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (93568491290131/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6445715435699/170000000000000 : ℚ), (-1130338356854499/1250000000000000 : ℚ), (-16774188855191/29000000000000 : ℚ)]
            pairSlope := ![(109439425179/332031250000 : ℚ), (8903943031713/4882812500000 : ℚ), (3157504666909/2265625000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (17/24 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(401/896 : ℚ), (223/256 : ℚ), (101/128 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1304696481113/5000000000000 : ℚ),(2609392962227/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212655662023/500000000000 : ℚ),(4253113240461/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(68498335051/625000000000 : ℚ),(1095973360817/10000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(521262354503/1000000000000 : ℚ),(5212623545031/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-123983462958871/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (286116877815309/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10733792936220123/76310000000000000 : ℚ), (-138879623210873/156250000000000 : ℚ), (-97652677503277/120000000000000 : ℚ)]
            pairSlope := ![(190945427595223/298085937500000 : ℚ), (8843945011533/4882812500000 : ℚ), (3224648379871/1875000000000 : ℚ)]
            pairLower := ![(443/1696 : ℚ), (17/24 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(261/448 : ℚ), (223/256 : ℚ), (55/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(729314487993/2000000000000 : ℚ),(1823286219983/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5298460700283/10000000000000 : ℚ),(1324615175071/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5331756009/200000000000 : ℚ),(266587800451/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1162649305051/5000000000000 : ℚ),(2325298610103/10000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-50107142594989/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (4576349093921/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10588835615305733/76310000000000000 : ℚ), (-1130338356854499/1250000000000000 : ℚ), (-99197014502339/120000000000000 : ℚ)]
            pairSlope := ![(747210203285133/1192343750000000 : ℚ), (8903943031713/4882812500000 : ℚ), (3241787843321/1875000000000 : ℚ)]
            pairLower := ![(443/1696 : ℚ), (17/24 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(261/448 : ℚ), (223/256 : ℚ), (55/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1789540806963/5000000000000 : ℚ),(3579081613927/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5200396697637/10000000000000 : ℚ),(2600198348819/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(124640496311/5000000000000 : ℚ),(249280992623/10000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(452664933449/2000000000000 : ℚ),(1131662333623/5000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-15258523614457/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (210749424699537/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33036703643/906250000000 : ℚ), (-9947755877950527/15230000000000000 : ℚ), (-3287037640148909/5755000000000000 : ℚ)]
            pairSlope := ![(726793537593/2265625000000 : ℚ), (89152503323521/59492187500000 : ℚ), (781992614187/562011718750 : ℚ)]
            pairLower := ![(1/8 : ℚ), (79/128 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(41/96 : ℚ), (213/268 : ℚ), (4031/5120 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140243783221/625000000000 : ℚ),(2243900531537/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(780553424813/2000000000000 : ℚ),(1951383562033/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(5243070052869/10000000000000 : ℚ),(524307005287/1000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-30557173867693/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (83517380999833/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10216795939343/290000000000000 : ℚ), (-2516053079314713/3807500000000000 : ℚ), (-3318190762451029/5755000000000000 : ℚ)]
            pairSlope := ![(1396171738719/4531250000000 : ℚ), (178530285283679/118984375000000 : ℚ), (390704138612/281005859375 : ℚ)]
            pairLower := ![(1/8 : ℚ), (79/128 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(41/96 : ℚ), (213/268 : ℚ), (4031/5120 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1091327638131/5000000000000 : ℚ),(2182655276263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3796244590901/10000000000000 : ℚ),(1898122295451/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(5180751987017/10000000000000 : ℚ),(2590375993509/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-103115600940743/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (254770012717191/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2932965118181/26000000000000 : ℚ), (-9947755877950527/15230000000000000 : ℚ), (-1937173100151197/2385000000000000 : ℚ)]
            pairSlope := ![(29622977329839/52812500000000 : ℚ), (89152503323521/59492187500000 : ℚ), (3200222391187/1863281250000 : ℚ)]
            pairLower := ![(221/928 : ℚ), (79/128 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(13/24 : ℚ), (213/268 : ℚ), (2197/2560 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3032811792373/10000000000000 : ℚ),(1516405896187/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2358981599233/5000000000000 : ℚ),(4717963198467/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(207720616633/10000000000000 : ℚ),(103860308317/5000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(827186161723/1250000000000 : ℚ),(1323497858757/2000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-41531540588227/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (101527051855163/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-72051161391661/650000000000000 : ℚ), (-2516053079314713/3807500000000000 : ℚ), (-327955358427103/397500000000000 : ℚ)]
            pairSlope := ![(36087200991813/66015625000000 : ℚ), (178530285283679/118984375000000 : ℚ), (536183027699/310546875000 : ℚ)]
            pairLower := ![(221/928 : ℚ), (79/128 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(13/24 : ℚ), (213/268 : ℚ), (2197/2560 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2966538613443/10000000000000 : ℚ),(741634653361/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(576858249177/1250000000000 : ℚ),(4614865993417/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(96670023099/5000000000000 : ℚ),(193340046199/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(1313417345913/2000000000000 : ℚ),(3283543364783/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/8 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 1 (3/8 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 1 (5/16 : ℚ)
        (.split 0 (1/16 : ℚ)
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-32867434095113/40000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (341658744935373/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-43945716448107/245000000000000 : ℚ), (-3005685861666667/2510000000000000 : ℚ), (-3164226491828339/3261250000000000 : ℚ)]
              pairSlope := ![(10908924989523/15312500000000 : ℚ), (1360951684854201/627500000000000 : ℚ), (97197377420913/50957031250000 : ℚ)]
              pairLower := ![(5/16 : ℚ), (233/277 : ℚ), (1341/1792 : ℚ)]
              pairUpper := ![(13/22 : ℚ), (11/12 : ℚ), (155/176 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604180773807/1250000000000 : ℚ),(4833446190457/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6327013795099/10000000000000 : ℚ),(63270137951/100000000000 : ℚ)⟩]
              lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3134264290149/5000000000000 : ℚ),(6268528580299/10000000000000 : ℚ)⟩, ⟨(4571356442013/10000000000000 : ℚ),(2285678221007/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩, ⟨(7095963647751/10000000000000 : ℚ),(886995455969/1250000000000 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-66763305238781/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (137332829345547/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-17396704158737/98000000000000 : ℚ), (-3074206003173947/2510000000000000 : ℚ), (-25793014555077649/26090000000000000 : ℚ)]
              pairSlope := ![(21396737721227/30625000000000 : ℚ), (688644749705577/313750000000000 : ℚ), (196000227168361/101914062500000 : ℚ)]
              pairLower := ![(5/16 : ℚ), (233/277 : ℚ), (1341/1792 : ℚ)]
              pairUpper := ![(13/22 : ℚ), (11/12 : ℚ), (155/176 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2384403758527/5000000000000 : ℚ),(953761503411/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48768760421/78125000000 : ℚ),(6242401333889/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3107273077883/5000000000000 : ℚ),(6214546155767/10000000000000 : ℚ)⟩, ⟨(901113757293/2000000000000 : ℚ),(2252784393233/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩, ⟨(3525513141079/5000000000000 : ℚ),(7051026282159/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-154143484665919/200000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (328157355345867/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-59034320512753/336250000000000 : ℚ), (-19090113642535587/17590000000000000 : ℚ), (-23001909390829639/23830000000000000 : ℚ)]
              pairSlope := ![(7358078166769/10507812500000 : ℚ), (3587974889228601/1759000000000000 : ℚ), (4424806801583/2327148437500 : ℚ)]
              pairLower := ![(5/16 : ℚ), (227/282 : ℚ), (1911/2560 : ℚ)]
              pairUpper := ![(871/1496 : ℚ), (65/73 : ℚ), (197/224 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4533631901937/10000000000000 : ℚ),(2266815950969/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151924701549/250000000000 : ℚ),(6076988061961/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(5566692373071/10000000000000 : ℚ),(347918273317/625000000000 : ℚ)⟩, ⟨(454104649621/1000000000000 : ℚ),(4541046496211/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2321313066359/10000000000000 : ℚ),(58032826659/250000000000 : ℚ)⟩, ⟨(913701533107/1250000000000 : ℚ),(7309612264857/10000000000000 : ℚ)⟩, ⟨(3534753762843/5000000000000 : ℚ),(7069507525687/10000000000000 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-62547821047793/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (131749494518697/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-18686505516257/107600000000000 : ℚ), (-19490077944264903/17590000000000000 : ℚ), (-23435151731116101/23830000000000000 : ℚ)]
              pairSlope := ![(4615675820239/6725000000000 : ℚ), (9061344424041597/4397500000000000 : ℚ), (4460939188111/2327148437500 : ℚ)]
              pairLower := ![(5/16 : ℚ), (227/282 : ℚ), (1911/2560 : ℚ)]
              pairUpper := ![(871/1496 : ℚ), (65/73 : ℚ), (197/224 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1116925375853/2500000000000 : ℚ),(4467701503413/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5988613387213/10000000000000 : ℚ),(2994306693607/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(86041126031/156250000000 : ℚ),(1101326413197/2000000000000 : ℚ)⟩, ⟨(2237571847/5000000000 : ℚ),(4475143694001/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(70605424057/312500000000 : ℚ),(90374942793/400000000000 : ℚ)⟩, ⟨(3633656499721/5000000000000 : ℚ),(7267312999443/10000000000000 : ℚ)⟩, ⟨(1756062950373/2500000000000 : ℚ),(7024251801493/10000000000000 : ℚ)⟩] }
          )
        )
        (.split 2 (13/32 : ℚ)
          (.cell
            { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-137241186091819/200000000000000 : ℚ)]
              slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (305016390546093/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1297202377773/8750000000000 : ℚ), (-39352189294861617/36610000000000000 : ℚ), (-14653430505460339/17130000000000000 : ℚ)]
              pairSlope := ![(209466853023/341796875000 : ℚ), (232152126908077/114406250000000 : ℚ), (23571087505823/13382812500000 : ℚ)]
              pairLower := ![(5/16 : ℚ), (213/268 : ℚ), (917/1280 : ℚ)]
              pairUpper := ![(265/512 : ℚ), (487/544 : ℚ), (295/352 : ℚ)]
              anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4036505473287/10000000000000 : ℚ),(504563184161/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5648451676779/10000000000000 : ℚ),(282422583839/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(4063780932503/10000000000000 : ℚ),(507972616563/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(463544234167/625000000000 : ℚ),(7416707746673/10000000000000 : ℚ)⟩, ⟨(1551651767349/2500000000000 : ℚ),(6206607069397/10000000000000 : ℚ)⟩] }
            { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-55569614985133/80000000000000 : ℚ)]
              slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (122195694737743/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-3067704725999/21000000000000 : ℚ), (-10042609736353377/9152500000000000 : ℚ), (-620661584380141/713750000000000 : ℚ)]
              pairSlope := ![(61325855861/102539062500 : ℚ), (2344853347974399/1144062500000000 : ℚ), (3951656771843/2230468750000 : ℚ)]
              pairLower := ![(5/16 : ℚ), (213/268 : ℚ), (917/1280 : ℚ)]
              pairUpper := ![(265/512 : ℚ), (487/544 : ℚ), (295/352 : ℚ)]
              anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1984629106611/5000000000000 : ℚ),(3969258213223/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2777174880403/5000000000000 : ℚ),(5554349760807/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(3996577661153/10000000000000 : ℚ),(1998288830577/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(184394378903/250000000000 : ℚ),(7375775156121/10000000000000 : ℚ)⟩, ⟨(6152026809431/10000000000000 : ℚ),(769003351179/1250000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-159986614193561/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (335935575156159/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-7563252765281/30000000000000 : ℚ), (-4680172621563807/4055000000000000 : ℚ), (-1217546877005063/1273750000000000 : ℚ)]
              pairSlope := ![(784519604033/937500000000 : ℚ), (429939872122853/202750000000000 : ℚ), (3753995022899/1990234375000 : ℚ)]
              pairLower := ![(13/32 : ℚ), (441/536 : ℚ), (1933/2560 : ℚ)]
              pairUpper := ![(19/32 : ℚ), (31/34 : ℚ), (19/22 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18821954611/40000000000 : ℚ),(4705488652751/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3110514584779/5000000000000 : ℚ),(6221029169559/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(590526320447/1000000000000 : ℚ),(5905263204471/10000000000000 : ℚ)⟩, ⟨(4683581690369/10000000000000 : ℚ),(468358169037/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(1558523994821/2000000000000 : ℚ),(3896309987053/5000000000000 : ℚ)⟩, ⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-64963571154661/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (134965274758149/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-3760746205189/15000000000000 : ℚ), (-4783687815154443/4055000000000000 : ℚ), (-7441156096426511/7642500000000000 : ℚ)]
              pairSlope := ![(386189487871/468750000000 : ℚ), (27176125657997/12671875000000 : ℚ), (5675455629503/2985351562500 : ℚ)]
              pairLower := ![(13/32 : ℚ), (441/536 : ℚ), (1933/2560 : ℚ)]
              pairUpper := ![(19/32 : ℚ), (31/34 : ℚ), (19/22 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2320127541237/5000000000000 : ℚ),(185610203299/400000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6134785216279/10000000000000 : ℚ),(153369630407/250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(5847940555853/10000000000000 : ℚ),(2923970277927/5000000000000 : ℚ)⟩, ⟨(923650542467/2000000000000 : ℚ),(288640794521/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(7756711453693/10000000000000 : ℚ),(3878355726847/5000000000000 : ℚ)⟩, ⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩] }
          )
        )
      )
      (.split 1 (5/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-184782743347931/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (367838185206159/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-910981232531111/2938000000000000 : ℚ), (-19762788219071/17500000000000 : ℚ), (-71310163272543041/62285000000000000 : ℚ)]
            pairSlope := ![(224078926511957/229531250000000 : ℚ), (18326583620901/8750000000000 : ℚ), (6424392009123/3041259765625 : ℚ)]
            pairLower := ![(603/1472 : ℚ), (227/282 : ℚ), (8293/10240 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (11/12 : ℚ), (81/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1086957313811/2000000000000 : ℚ),(169837080283/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3405909122279/5000000000000 : ℚ),(6811818244559/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(898474293237/10000000000000 : ℚ),(449237146619/5000000000000 : ℚ)⟩, ⟨(5566692373071/10000000000000 : ℚ),(347918273317/625000000000 : ℚ)⟩, ⟨(5658634115881/10000000000000 : ℚ),(2829317057941/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111110520717/312500000000 : ℚ),(711107332589/2000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩, ⟨(7994776664653/10000000000000 : ℚ),(3997388332327/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-75232674518201/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (148177309316091/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4550095133000919/14690000000000000 : ℚ), (-242309789206003/210000000000000 : ℚ), (-145757868221206301/124570000000000000 : ℚ)]
            pairSlope := ![(221698355459207/229531250000000 : ℚ), (9264100188221/4375000000000 : ℚ), (12993374011057/6082519531250 : ℚ)]
            pairLower := ![(603/1472 : ℚ), (227/282 : ℚ), (8293/10240 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (11/12 : ℚ), (81/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335860154099/625000000000 : ℚ),(1074752493117/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168383306041/250000000000 : ℚ),(6735332241641/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(859263038531/10000000000000 : ℚ),(214815759633/2500000000000 : ℚ)⟩, ⟨(86041126031/156250000000 : ℚ),(1101326413197/2000000000000 : ℚ)⟩, ⟨(1399820043473/2500000000000 : ℚ),(5599280173893/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(872024323247/2500000000000 : ℚ),(3488097292989/10000000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩, ⟨(3980855906133/5000000000000 : ℚ),(7961711812267/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-176209199776893/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (356997988551051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-125176469685337/392500000000000 : ℚ), (-1468699393742601/1332500000000000 : ℚ), (-74358302237417401/68590000000000000 : ℚ)]
            pairSlope := ![(2435395925367/2453125000000 : ℚ), (2749685296126957/1332500000000000 : ℚ), (27368027717701/13396484375000 : ℚ)]
            pairLower := ![(239/576 : ℚ), (213/268 : ℚ), (4031/5120 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (31/34 : ℚ), (10/11 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161956985089/312500000000 : ℚ),(5182623522849/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(826384232757/1250000000000 : ℚ),(6611073862057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(186021706009/2000000000000 : ℚ),(465054265023/5000000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(5243070052869/10000000000000 : ℚ),(524307005287/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(1558523994821/2000000000000 : ℚ),(3896309987053/5000000000000 : ℚ)⟩, ⟨(386553628633/500000000000 : ℚ),(7731072572661/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-71678940974323/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (143684053935389/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-500425043611427/1570000000000000 : ℚ), (-2999950133955927/2665000000000000 : ℚ), (-75919240471257891/68590000000000000 : ℚ)]
            pairSlope := ![(24106770502461/24531250000000 : ℚ), (1389369895455023/666250000000000 : ℚ), (27649223108463/13396484375000 : ℚ)]
            pairLower := ![(239/576 : ℚ), (213/268 : ℚ), (4031/5120 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (31/34 : ℚ), (10/11 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5119924355307/10000000000000 : ℚ),(1279981088827/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6531093360699/10000000000000 : ℚ),(65310933607/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(890086877271/10000000000000 : ℚ),(111260859659/1250000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(5180751987017/10000000000000 : ℚ),(2590375993509/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(7756711453693/10000000000000 : ℚ),(3878355726847/5000000000000 : ℚ)⟩, ⟨(153886354483/200000000000 : ℚ),(7694317724151/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-135123519750549/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (302044523232627/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-211978533073/1181250000000 : ℚ), (-590631942467467/678000000000000 : ℚ), (-6886613876052887/7295000000000000 : ℚ)]
          pairSlope := ![(52616082667697/73828125000000 : ℚ), (75445799749337/42375000000000 : ℚ), (1075099869741/569921875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (29/40 : ℚ), (137/192 : ℚ)]
          pairUpper := ![(2005/3392 : ℚ), (497/592 : ℚ), (2313/2560 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(993555292283/2500000000000 : ℚ),(3974221169133/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55934170969/100000000000 : ℚ),(5593417096901/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(4020057026613/10000000000000 : ℚ),(2010028513307/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2418121063681/10000000000000 : ℚ),(1209060531841/5000000000000 : ℚ)⟩, ⟨(6235821017349/10000000000000 : ℚ),(124716420347/200000000000 : ℚ)⟩, ⟨(7603723259083/10000000000000 : ℚ),(1900930814771/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-54696408364973/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (120970263798439/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6713313971407/37800000000000 : ℚ), (-750745026479071/847500000000000 : ℚ), (-14029176679410379/14590000000000000 : ℚ)]
          pairSlope := ![(2064046014949/2953125000000 : ℚ), (37956757859573/21187500000000 : ℚ), (1354673118201/712402343750 : ℚ)]
          pairLower := ![(5/16 : ℚ), (29/40 : ℚ), (137/192 : ℚ)]
          pairUpper := ![(2005/3392 : ℚ), (497/592 : ℚ), (2313/2560 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1953443155891/5000000000000 : ℚ),(3906886311783/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2749324177237/5000000000000 : ℚ),(219945934179/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1976392445019/5000000000000 : ℚ),(3952784890039/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2355379911699/10000000000000 : ℚ),(23553799117/100000000000 : ℚ)⟩, ⟨(6181521377913/10000000000000 : ℚ),(3090760688957/5000000000000 : ℚ)⟩, ⟨(3782623269287/5000000000000 : ℚ),(302609861543/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-157993714115883/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (66658938099669/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1227314129022751/4230000000000000 : ℚ), (-1469968172280731/1515000000000000 : ℚ), (-103307079545911/99687500000000 : ℚ)]
          pairSlope := ![(122993840254663/132187500000000 : ℚ), (18020652581209/9468750000000 : ℚ), (198756078099/99687500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (61/80 : ℚ), (289/384 : ℚ)]
          pairUpper := ![(139/212 : ℚ), (32/37 : ℚ), (147/160 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4646873944583/10000000000000 : ℚ),(580859243073/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6172123898117/10000000000000 : ℚ),(3086061949059/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4808920413377/10000000000000 : ℚ),(2404460206689/5000000000000 : ℚ)⟩, ⟨(4642264374341/10000000000000 : ℚ),(2321132187171/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1599569595543/5000000000000 : ℚ),(3199139191087/10000000000000 : ℚ)⟩, ⟨(1351419814161/2000000000000 : ℚ),(3378549535403/5000000000000 : ℚ)⟩, ⟨(7954865675991/10000000000000 : ℚ),(994358209499/1250000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-64139451261799/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (133873195225319/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1224302944602053/4230000000000000 : ℚ), (-2995409838447959/3030000000000000 : ℚ), (-3372774062372183/3190000000000000 : ℚ)]
          pairSlope := ![(121503321328757/132187500000000 : ℚ), (18167586725687/9468750000000 : ℚ), (10033413236547/4984375000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (61/80 : ℚ), (289/384 : ℚ)]
          pairUpper := ![(139/212 : ℚ), (32/37 : ℚ), (147/160 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4581389375841/10000000000000 : ℚ),(2290694687921/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3042572618757/5000000000000 : ℚ),(1217029047503/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2372081390461/5000000000000 : ℚ),(4744162780923/10000000000000 : ℚ)⟩, ⟨(4576760647537/10000000000000 : ℚ),(2288380323769/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(783081730381/2500000000000 : ℚ),(125293076861/400000000000 : ℚ)⟩, ⟨(3354113105363/5000000000000 : ℚ),(6708226210727/10000000000000 : ℚ)⟩, ⟨(3960615863193/5000000000000 : ℚ),(7921231726387/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-24299689561627/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (282492630922833/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-70888385379949/471250000000000 : ℚ), (-1849339936350361/1810000000000000 : ℚ), (-119699670459297/162500000000000 : ℚ)]
            pairSlope := ![(9127506142237/14726562500000 : ℚ), (1391390930139/707031250000 : ℚ), (14317666987371/8886718750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (37/48 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(937/1792 : ℚ), (455/512 : ℚ), (2303/2816 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3573483759061/10000000000000 : ℚ),(1786741879531/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5231345017089/10000000000000 : ℚ),(523134501709/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(868268979537/5000000000000 : ℚ),(69461518363/400000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(5810125003469/10000000000000 : ℚ),(581012500347/1000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-49084432115919/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (112917165251869/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-55898724908747/377000000000000 : ℚ), (-377217232804829/362000000000000 : ℚ), (-37341594062283/50000000000000 : ℚ)]
            pairSlope := ![(4455413070227/7363281250000 : ℚ), (7020696343227/3535156250000 : ℚ), (552520736603/341796875000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (37/48 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(937/1792 : ℚ), (455/512 : ℚ), (2303/2816 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3506030865421/10000000000000 : ℚ),(1753015432711/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5132598420539/10000000000000 : ℚ),(256629921027/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1681141852971/10000000000000 : ℚ),(420285463243/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1437998884929/2500000000000 : ℚ),(5751995539717/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-145075947243601/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (63173384248077/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-27389373367167/107500000000000 : ℚ), (-1383087732763/1250000000000 : ℚ), (-427337937486171/505000000000000 : ℚ)]
            pairSlope := ![(1416663686389/1679687500000 : ℚ), (129177356229/62500000000 : ℚ), (553286938391/315625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (77/96 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(67/112 : ℚ), (29/32 : ℚ), (149/176 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(426693962481/1000000000000 : ℚ),(4266939624811/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5849387430377/10000000000000 : ℚ),(2924693715189/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(110261177079/200000000000 : ℚ),(5513058853951/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(2497544908731/10000000000000 : ℚ),(624386227183/2500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(6378502375657/10000000000000 : ℚ),(3189251187829/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-58802371162259/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (126672801015827/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27244352861279/107500000000000 : ℚ), (-22601748149801/20000000000000 : ℚ), (-868691687321637/1010000000000000 : ℚ)]
            pairSlope := ![(1395089449131/1679687500000 : ℚ), (1305465477243/625000000000 : ℚ), (3478053921397/1972656250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (77/96 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(67/112 : ℚ), (29/32 : ℚ), (149/176 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4200169368731/10000000000000 : ℚ),(1050042342183/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1439463647907/2500000000000 : ℚ),(5757854591629/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(5452599549717/10000000000000 : ℚ),(2726299774859/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2434199366619/10000000000000 : ℚ),(121709968331/500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3162804921999/5000000000000 : ℚ),(6325609843999/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 1 (7/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-167890523072463/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (346291664493123/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19646107746136681/60145000000000000 : ℚ), (-2675807475992769/2495000000000000 : ℚ), (-153568929705071057/149790000000000000 : ℚ)]
            pairSlope := ![(946355570461041/939765625000000 : ℚ), (316446770094653/155937500000000 : ℚ), (1444107320194/731396484375 : ℚ)]
            pairLower := ![(1423/3392 : ℚ), (199/254 : ℚ), (7831/10240 : ℚ)]
            pairUpper := ![(9/13 : ℚ), (29/32 : ℚ), (79/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4937956560953/10000000000000 : ℚ),(2468978280477/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1603202150431/2500000000000 : ℚ),(256512344069/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(958125618499/10000000000000 : ℚ),(1916251237/20000000000 : ℚ)⟩, ⟨(5174307939961/10000000000000 : ℚ),(2587153969981/5000000000000 : ℚ)⟩, ⟨(1211815855259/2500000000000 : ℚ),(4847263421037/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3705166461637/10000000000000 : ℚ),(1852583230819/5000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1868228273529/2500000000000 : ℚ),(7472913094117/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-2729356348783/3200000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (139250225849273/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-245541870049877/751812500000000 : ℚ), (-1365720327126449/1247500000000000 : ℚ), (-156635124793349867/149790000000000000 : ℚ)]
            pairSlope := ![(187426077085611/187953125000000 : ℚ), (319635882955937/155937500000000 : ℚ), (29150182613783/14627929687500 : ℚ)]
            pairLower := ![(1423/3392 : ℚ), (199/254 : ℚ), (7831/10240 : ℚ)]
            pairUpper := ![(9/13 : ℚ), (29/32 : ℚ), (79/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194954024913/400000000000 : ℚ),(2436925311413/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6329555720421/10000000000000 : ℚ),(3164777860211/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(917402470609/10000000000000 : ℚ),(91740247061/1000000000000 : ℚ)⟩, ⟨(5111557369091/10000000000000 : ℚ),(1277889342273/2500000000000 : ℚ)⟩, ⟨(4782692786913/10000000000000 : ℚ),(2391346393457/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3637664837599/10000000000000 : ℚ),(4547081047/12500000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3716354694083/5000000000000 : ℚ),(7432709388167/10000000000000 : ℚ)⟩] }
        )
        (.split 2 (13/32 : ℚ)
          (.cell
            { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-149070507900293/200000000000000 : ℚ)]
              slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (321315338362419/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-2691503334004571/9111250000000000 : ℚ), (-535325371209573/530000000000000 : ℚ), (-404986656811119/432500000000000 : ℚ)]
              pairSlope := ![(1588079798201491/1708359375000000 : ℚ), (3234279863577/1656250000000 : ℚ), (12596830686231/6757812500000 : ℚ)]
              pairLower := ![(3063/7232 : ℚ), (37/48 : ℚ), (95/128 : ℚ)]
              pairUpper := ![(573/896 : ℚ), (141/160 : ℚ), (609/704 : ℚ)]
              anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1096106675737/2500000000000 : ℚ),(4384426702949/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1487571010937/2500000000000 : ℚ),(5950284043749/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(983103323333/10000000000000 : ℚ),(491551661667/5000000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1495394770517/5000000000000 : ℚ),(598157908207/2000000000000 : ℚ)⟩, ⟨(444270696131/625000000000 : ℚ),(7108331138097/10000000000000 : ℚ)⟩, ⟨(6761149055159/10000000000000 : ℚ),(169028726379/250000000000 : ℚ)⟩] }
            { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-60451851329979/80000000000000 : ℚ)]
              slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (128922623454647/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-5369799105275041/18222500000000000 : ℚ), (-545838713903287/530000000000000 : ℚ), (-206187329431343/216250000000000 : ℚ)]
              pairSlope := ![(522827685316923/569453125000000 : ℚ), (6526287270417/3312500000000 : ℚ), (12692131601149/6757812500000 : ℚ)]
              pairLower := ![(3063/7232 : ℚ), (37/48 : ℚ), (95/128 : ℚ)]
              pairUpper := ![(573/896 : ℚ), (141/160 : ℚ), (609/704 : ℚ)]
              anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4317989380711/10000000000000 : ℚ),(539748672589/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2930059623969/5000000000000 : ℚ),(5860119247939/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(941767270437/10000000000000 : ℚ),(470883635219/5000000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(731169711399/2500000000000 : ℚ),(2924678845597/10000000000000 : ℚ)⟩, ⟨(7063543230669/10000000000000 : ℚ),(706354323067/1000000000000 : ℚ)⟩, ⟨(6712321382259/10000000000000 : ℚ),(335616069113/500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-171052335623731/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (350383637938419/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-53153398593403/128066406250000 : ℚ), (-128784629831297/117500000000000 : ℚ), (-3160675329160637/3070000000000000 : ℚ)]
              pairSlope := ![(436673348598739/384199218750000 : ℚ), (6033134691903/2937500000000 : ℚ), (94792005759/47968750000 : ℚ)]
              pairLower := ![(7263/14464 : ℚ), (77/96 : ℚ), (199/256 : ℚ)]
              pairUpper := ![(39/56 : ℚ), (9/10 : ℚ), (39/44 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1006190209551/2000000000000 : ℚ),(1257737761939/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1622146471937/2500000000000 : ℚ),(6488585887749/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1556806383787/10000000000000 : ℚ),(389201595947/2500000000000 : ℚ)⟩, ⟨(110261177079/200000000000 : ℚ),(5513058853951/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3765015479103/10000000000000 : ℚ),(58828366861/156250000000 : ℚ)⟩, ⟨(7524103751251/10000000000000 : ℚ),(1881025937813/2500000000000 : ℚ)⟩, ⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-69542953123389/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (140944372414439/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-5461914652047623/13114000000000000 : ℚ), (-263018376342917/235000000000000 : ℚ), (-402984530618239/383750000000000 : ℚ)]
              pairSlope := ![(867498817368953/768398437500000 : ℚ), (1523978438031/734375000000 : ℚ), (23917789250949/11992187500000 : ℚ)]
              pairLower := ![(7263/14464 : ℚ), (77/96 : ℚ), (199/256 : ℚ)]
              pairUpper := ![(39/56 : ℚ), (9/10 : ℚ), (39/44 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2483676897263/5000000000000 : ℚ),(4967353794527/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3203281191237/5000000000000 : ℚ),(256262495299/400000000000 : ℚ)⟩]
              lowerPowers := ![⟨(150409748589/1000000000000 : ℚ),(1504097485891/10000000000000 : ℚ)⟩, ⟨(5452599549717/10000000000000 : ℚ),(2726299774859/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(115547516833/312500000000 : ℚ),(3697520538657/10000000000000 : ℚ)⟩, ⟨(299382832017/400000000000 : ℚ),(3742285400213/5000000000000 : ℚ)⟩, ⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩] }
          )
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-118577979402381/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (278198014396437/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-22886845537053/130000000000000 : ℚ), (-21979972379600661/25990000000000000 : ℚ), (-233280631178913/302500000000000 : ℚ)]
          pairSlope := ![(5702151233889/8125000000000 : ℚ), (178052842165181/101523437500000 : ℚ), (786404152627/472656250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (179/256 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(7/12 : ℚ), (57/67 : ℚ), (541/640 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87189690737/250000000000 : ℚ),(3487587629481/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030363016283/2000000000000 : ℚ),(643976885177/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(1615846685351/2500000000000 : ℚ),(1292677348281/2000000000000 : ℚ)⟩, ⟨(1270505886891/2000000000000 : ℚ),(794066179307/1250000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-47883006067313/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (111150440979941/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-141503577681/812500000000 : ℚ), (-22340684130301093/25990000000000000 : ℚ), (-946955118645999/1210000000000000 : ℚ)]
          pairSlope := ![(2794673939961/4062500000000 : ℚ), (35817641751243/20304687500000 : ℚ), (1579648473351/945312500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (179/256 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(7/12 : ℚ), (57/67 : ℚ), (541/640 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855053679773/2500000000000 : ℚ),(3420214719093/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1010458554363/2000000000000 : ℚ),(631536596477/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(1602839934763/2500000000000 : ℚ),(6411359739053/10000000000000 : ℚ)⟩, ⟨(3149688138511/5000000000000 : ℚ),(6299376277023/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-144580932887421/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (315187895177721/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4321824187112757/14770000000000000 : ℚ), (-21979972379600661/25990000000000000 : ℚ), (-974293815169393/990000000000000 : ℚ)]
          pairSlope := ![(108564621070161/115390625000000 : ℚ), (178052842165181/101523437500000 : ℚ), (2982957093217/1546875000000 : ℚ)]
          pairLower := ![(745/1856 : ℚ), (179/256 : ℚ), (95/128 : ℚ)]
          pairUpper := ![(2/3 : ℚ), (57/67 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26577377369/62500000000 : ℚ),(4252380379041/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5836812873661/10000000000000 : ℚ),(2918406436831/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26577335209/312500000000 : ℚ),(850474726689/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩, ⟨(1615846685351/2500000000000 : ℚ),(1292677348281/2000000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-58598022211719/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (126392489423563/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4312575834681727/14770000000000000 : ℚ), (-22340684130301093/25990000000000000 : ℚ), (-248262941301773/247500000000000 : ℚ)]
          pairSlope := ![(214587745805733/230781250000000 : ℚ), (35817641751243/20304687500000 : ℚ), (1504329698137/773437500000 : ℚ)]
          pairLower := ![(745/1856 : ℚ), (179/256 : ℚ), (95/128 : ℚ)]
          pairUpper := ![(2/3 : ℚ), (57/67 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4185573015121/10000000000000 : ℚ),(2092786507561/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179534786113/312500000000 : ℚ),(5745113155617/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(812531725993/10000000000000 : ℚ),(406265862997/5000000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩, ⟨(1602839934763/2500000000000 : ℚ),(6411359739053/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-133569698375089/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (299852955034479/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-786502611686563/15130000000000000 : ℚ), (-1346908647053927/1827500000000000 : ℚ), (-548737918783441/530000000000000 : ℚ)]
            pairSlope := ![(3874738900031/7387695312500 : ℚ), (743695169441169/456875000000000 : ℚ), (8270433447881/4140625000000 : ℚ)]
            pairLower := ![(19/184 : ℚ), (42/67 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(79/128 : ℚ), (41/48 : ℚ), (655/704 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1964260270221/5000000000000 : ℚ),(3928520540443/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2776416250319/5000000000000 : ℚ),(5552832500639/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5439595541/2500000000000 : ℚ),(4351676433/2000000000000 : ℚ)⟩, ⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩, ⟨(2057526033493/2500000000000 : ℚ),(8230104133973/10000000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-54055860685131/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (120066811291383/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-77105240820237/1513000000000000 : ℚ), (-2731948990937777/3655000000000000 : ℚ), (-3499231849107/3312500000000 : ℚ)]
            pairSlope := ![(60559596655351/118203125000000 : ℚ), (11664560174283/7138671875000 : ℚ), (20876950886517/10351562500000 : ℚ)]
            pairLower := ![(19/184 : ℚ), (42/67 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(79/128 : ℚ), (41/48 : ℚ), (655/704 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3861132906079/10000000000000 : ℚ),(24132080663/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2728791165713/5000000000000 : ℚ),(5457582331427/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3884663321/2000000000000 : ℚ),(9711658303/5000000000000 : ℚ)⟩, ⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩, ⟨(1640094068647/2000000000000 : ℚ),(2050117585809/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-7176039386399/8000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (361055957247459/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-291020429544821/1230000000000000 : ℚ), (-1346908647053927/1827500000000000 : ℚ), (-607211828307/429687500000 : ℚ)]
            pairSlope := ![(18452294342173/19218750000000 : ℚ), (743695169441169/456875000000000 : ℚ), (1036899328307/429687500000 : ℚ)]
            pairLower := ![(103/368 : ℚ), (42/67 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(25/32 : ℚ), (41/48 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5276499548821/10000000000000 : ℚ),(2638249774411/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1671555357627/2500000000000 : ℚ),(6686221430509/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80317726179/2500000000000 : ℚ),(321270904717/10000000000000 : ℚ)⟩, ⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-73001569697263/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (29073123236861/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-871479997580771/3690000000000000 : ℚ), (-2731948990937777/3655000000000000 : ℚ), (-93450499313/64453125000 : ℚ)]
            pairSlope := ![(109720771633769/115312500000000 : ℚ), (11664560174283/7138671875000 : ℚ), (157903624313/64453125000 : ℚ)]
            pairLower := ![(103/368 : ℚ), (42/67 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(25/32 : ℚ), (41/48 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5214397835517/10000000000000 : ℚ),(2607198917759/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6607528008377/10000000000000 : ℚ),(3303764004189/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(150726936031/5000000000000 : ℚ),(301453872063/10000000000000 : ℚ)⟩, ⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-118878422634311/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (278641616887629/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2025490041329/26250000000000 : ℚ), (-631759633720013/970000000000000 : ℚ), (-35672582913293/39250000000000 : ℚ)]
            pairSlope := ![(386862864013/656250000000 : ℚ), (11492306461209/7578125000000 : ℚ), (45403901021633/24531250000000 : ℚ)]
            pairLower := ![(59/424 : ℚ), (7/12 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(41/64 : ℚ), (107/128 : ℚ), (641/704 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27971393561/80000000000 : ℚ),(1748212097563/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5160029942363/10000000000000 : ℚ),(1290007485591/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48686955567/10000000000000 : ℚ),(3042934723/625000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩, ⟨(3881865684139/5000000000000 : ℚ),(7763731368279/10000000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-48006577731823/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (111332893743709/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-645610844185063/8505000000000000 : ℚ), (-15983974863523/24250000000000 : ℚ), (-1452589986737043/1570000000000000 : ℚ)]
            pairSlope := ![(153414946960651/265781250000000 : ℚ), (11513483190981/7578125000000 : ℚ), (1829875313849/981250000000 : ℚ)]
            pairLower := ![(59/424 : ℚ), (7/12 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(41/64 : ℚ), (107/128 : ℚ), (641/704 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3429041266557/10000000000000 : ℚ),(1714520633279/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5060586079259/10000000000000 : ℚ),(253029303963/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44115065297/10000000000000 : ℚ),(22057532649/5000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩, ⟨(309096978583/400000000000 : ℚ),(120741007259/156250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-173352412426347/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (70668556412967/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1259572022775303/4060000000000000 : ℚ), (-631759633720013/970000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(275171450299747/253750000000000 : ℚ), (11492306461209/7578125000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(283/848 : ℚ), (7/12 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (107/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5098600365479/10000000000000 : ℚ),(127465009137/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1635846213263/2500000000000 : ℚ),(6543384853053/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(64575025721/1250000000000 : ℚ),(516600205769/10000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-70495506279839/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (5686794856039/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-630945666048783/2030000000000000 : ℚ), (-15983974863523/24250000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(13675426142709/12687500000000 : ℚ), (11513483190981/7578125000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(283/848 : ℚ), (7/12 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (107/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5035393305701/10000000000000 : ℚ),(2517696652851/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3231133440931/5000000000000 : ℚ),(6462266881863/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(122254291367/2500000000000 : ℚ),(489017165469/10000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/8 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-98681039423463/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (247815383565393/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-768903979373989/54585000000000000 : ℚ), (-95437254529/203125000000 : ℚ), (-1868924091072041/1817500000000000 : ℚ)]
            pairSlope := ![(1262881123856261/3411562500000000 : ℚ), (40542969807713/32500000000000 : ℚ), (1412228786973/709960937500 : ℚ)]
            pairLower := ![(1/26 : ℚ), (1/2 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(905/1696 : ℚ), (113/148 : ℚ), (1189/1280 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2902383512453/10000000000000 : ℚ),(1451191756227/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4589173769729/10000000000000 : ℚ),(458917376973/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1512070221/10000000000000 : ℚ),(756035111/5000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(4428587321027/10000000000000 : ℚ),(1107146830257/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(183443097277/1000000000000 : ℚ),(1834430972771/10000000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(1638906150591/2000000000000 : ℚ),(2048632688239/2500000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-7942621086181/16000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (98675241559961/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-248731395403039/18195000000000000 : ℚ), (-18437729092571/39000000000000 : ℚ), (-3813260711953849/3635000000000000 : ℚ)]
            pairSlope := ![(407987162615591/1137187500000000 : ℚ), (60587784445529/48750000000000 : ℚ), (11406239266893/5679687500000 : ℚ)]
            pairLower := ![(1/26 : ℚ), (1/2 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(905/1696 : ℚ), (113/148 : ℚ), (1189/1280 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35458129849/125000000000 : ℚ),(2836650387921/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179409530109/400000000000 : ℚ),(2242619126363/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(256952761/2000000000000 : ℚ),(642381903/5000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(872458069349/2000000000000 : ℚ),(2181145173373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(888858265681/5000000000000 : ℚ),(1777716531363/10000000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(1020546262797/1250000000000 : ℚ),(8164370102377/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-133569698375089/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (299852955034479/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3037831877526971/26850000000000000 : ℚ), (-95437254529/203125000000 : ℚ), (-68864388559/48828125000 : ℚ)]
            pairSlope := ![(1132529729007781/1678125000000000 : ℚ), (40542969807713/32500000000000 : ℚ), (117692513559/48828125000 : ℚ)]
            pairLower := ![(19/104 : ℚ), (1/2 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(71/106 : ℚ), (113/148 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1964260270221/5000000000000 : ℚ),(3928520540443/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2776416250319/5000000000000 : ℚ),(5552832500639/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10154176463/1000000000000 : ℚ),(101541764631/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(26476570821/78125000000 : ℚ),(3389001065089/10000000000000 : ℚ)⟩, ⟨(301637396183/625000000000 : ℚ),(4826198338929/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-54055860685131/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (120066811291383/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25005639264733/223750000000000 : ℚ), (-18437729092571/39000000000000 : ℚ), (-2826115345777/1953125000000 : ℚ)]
            pairSlope := ![(5931831890101/8950000000000 : ℚ), (60587784445529/48750000000000 : ℚ), (4779240345777/1953125000000 : ℚ)]
            pairLower := ![(19/104 : ℚ), (1/2 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(71/106 : ℚ), (113/148 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3861132906079/10000000000000 : ℚ),(24132080663/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2728791165713/5000000000000 : ℚ),(5457582331427/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11658447801/1250000000000 : ℚ),(93267582409/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3321768248283/10000000000000 : ℚ),(830442062071/2500000000000 : ℚ)⟩, ⟨(4761524269187/10000000000000 : ℚ),(1190381067297/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-17629303672379/40000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (230812026070293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-69664150216759/2270000000000000 : ℚ), (-4842910743694507/12250000000000000 : ℚ), (-1291371309138379/1422500000000000 : ℚ)]
            pairSlope := ![(61087973170717/141875000000000 : ℚ), (216831037805383/191406250000000 : ℚ), (513808836227/277832031250 : ℚ)]
            pairLower := ![(17/232 : ℚ), (29/64 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (99/134 : ℚ), (2329/2560 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2592544657701/10000000000000 : ℚ),(1296272328851/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4274296779079/10000000000000 : ℚ),(106857419477/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1077220331/1250000000000 : ℚ),(8617762649/10000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(7746574692491/10000000000000 : ℚ),(1936643673123/2500000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-35399518948287/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (91712901403783/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13580066606479/454000000000000 : ℚ), (-303690797847951/765625000000000 : ℚ), (-5258347742029371/5690000000000000 : ℚ)]
            pairSlope := ![(59379146485121/141875000000000 : ℚ), (107726890008727/95703125000000 : ℚ), (517676901773/277832031250 : ℚ)]
            pairLower := ![(17/232 : ℚ), (29/64 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (99/134 : ℚ), (2329/2560 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2528537067733/10000000000000 : ℚ),(1264268533867/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2084384122813/5000000000000 : ℚ),(4168768245627/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1890525693/2500000000000 : ℚ),(7562102773/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(1927508036821/2500000000000 : ℚ),(1542006429457/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-129214634105199/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (293659484391063/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-545709793503663/3295000000000000 : ℚ), (-4842910743694507/12250000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(325477914183321/411875000000000 : ℚ), (216831037805383/191406250000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(109/464 : ℚ), (29/64 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(17/24 : ℚ), (99/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3800430414857/10000000000000 : ℚ),(1900215207429/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2719069299917/5000000000000 : ℚ),(1087627719967/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25024361773/1250000000000 : ℚ),(40038978837/2000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-10452253690051/16000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (117514668164553/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1083179381630283/6590000000000000 : ℚ), (-303690797847951/765625000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(320833246519293/411875000000000 : ℚ), (107726890008727/95703125000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(109/464 : ℚ), (29/64 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(17/24 : ℚ), (99/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(746589549289/2000000000000 : ℚ),(1866473873223/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5341575825661/10000000000000 : ℚ),(2670787912831/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(186208037429/10000000000000 : ℚ),(18620803743/1000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (3/8 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 0 (1/8 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (1/8 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-176805469618617/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (357758128186947/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-498664964135173/1750000000000000 : ℚ), (-9062449079198317/9430000000000000 : ℚ), (-42223477201127/35000000000000 : ℚ)]
          pairSlope := ![(6506671788637/6835937500000 : ℚ), (559465476583461/294687500000000 : ℚ), (1194920001/546875000 : ℚ)]
          pairLower := ![(137/368 : ℚ), (99/134 : ℚ), (1049/1280 : ℚ)]
          pairUpper := ![(179/256 : ℚ), (85/96 : ℚ), (121/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2600080435567/5000000000000 : ℚ),(1040032174227/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331257526099/500000000000 : ℚ),(6625150521981/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(173498781713/2500000000000 : ℚ),(693995126853/10000000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(5842879100377/10000000000000 : ℚ),(2921439550189/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩, ⟨(8591195102677/10000000000000 : ℚ),(4295597551339/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-14385198594079/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (143999001967249/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5475126825112537/19250000000000000 : ℚ), (-23081753082903/23575000000000 : ℚ), (-496744491476983/402500000000000 : ℚ)]
          pairSlope := ![(70790779435603/75195312500000 : ℚ), (282010393281093/147343750000000 : ℚ), (2782046571447/1257812500000 : ℚ)]
          pairLower := ![(137/368 : ℚ), (99/134 : ℚ), (1049/1280 : ℚ)]
          pairUpper := ![(179/256 : ℚ), (85/96 : ℚ), (121/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1027514185291/2000000000000 : ℚ),(642196365807/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6545409180329/10000000000000 : ℚ),(654540918033/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(330270711973/5000000000000 : ℚ),(660541423947/10000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(578502414621/1000000000000 : ℚ),(5785024146211/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩, ⟨(8567070717657/10000000000000 : ℚ),(4283535358829/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-209982698296699/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (398671482904623/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-62349972851569/126250000000000 : ℚ), (-1088144948957139/980000000000000 : ℚ), (-222782348971041/170000000000000 : ℚ)]
          pairSlope := ![(65115263131/50500000000 : ℚ), (508079471027727/245000000000000 : ℚ), (12895371806361/5611328125000 : ℚ)]
          pairLower := ![(373/736 : ℚ), (213/268 : ℚ), (2197/2560 : ℚ)]
          pairUpper := ![(25/32 : ℚ), (11/12 : ℚ), (169/176 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6175961714607/10000000000000 : ℚ),(385997607163/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3691402619487/5000000000000 : ℚ),(295312209559/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(399009977693/2500000000000 : ℚ),(1596039910773/10000000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(827186161723/1250000000000 : ℚ),(1323497858757/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩, ⟨(4481051174743/5000000000000 : ℚ),(8962102349487/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-85695257864633/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (160978639151847/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-125595835332321/252500000000000 : ℚ), (-1111477739075079/980000000000000 : ℚ), (-114124365362711/85000000000000 : ℚ)]
          pairSlope := ![(20292949678597/15781250000000 : ℚ), (513525625844121/245000000000000 : ℚ), (6536330867847/2805664062500 : ℚ)]
          pairLower := ![(373/736 : ℚ), (213/268 : ℚ), (2197/2560 : ℚ)]
          pairUpper := ![(25/32 : ℚ), (11/12 : ℚ), (169/176 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382568115467/625000000000 : ℚ),(6121089847473/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3658605435269/5000000000000 : ℚ),(7317210870539/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1542713564209/10000000000000 : ℚ),(154271356421/1000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(1313417345913/2000000000000 : ℚ),(3283543364783/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩, ⟨(8943934317873/10000000000000 : ℚ),(4471967158937/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (5/16 : ℚ)
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-43402989128471/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (407026547642619/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-147930421412899/291250000000000 : ℚ), (-988317164062367/1005000000000000 : ℚ), (-61239424039/40332031250 : ℚ)]
            pairSlope := ![(24168530939759/18203125000000 : ℚ), (5034885215591/2617187500000 : ℚ), (101571455289/40332031250 : ℚ)]
            pairLower := ![(365/736 : ℚ), (106/141 : ℚ), (4707/5120 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (85/96 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6382792518891/10000000000000 : ℚ),(1595698129723/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471095541253/625000000000 : ℚ),(7537528660049/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(301058318047/2000000000000 : ℚ),(376322897559/2500000000000 : ℚ)⟩, ⟨(4628435671473/10000000000000 : ℚ),(2314217835737/5000000000000 : ℚ)⟩, ⟨(7968570894219/10000000000000 : ℚ),(398428544711/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-88619205182281/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (32890520057593/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1192942024534121/2330000000000000 : ℚ), (-402911606189713/402000000000000 : ℚ), (-22468346938/14404296875 : ℚ)]
            pairSlope := ![(96511092962053/72812500000000 : ℚ), (40621965626483/20937500000000 : ℚ), (36872643813/14404296875 : ℚ)]
            pairLower := ![(365/736 : ℚ), (106/141 : ℚ), (4707/5120 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (85/96 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(791242903413/1250000000000 : ℚ),(1265988645461/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7475118194907/10000000000000 : ℚ),(1868779548727/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1453420855917/10000000000000 : ℚ),(726710427959/5000000000000 : ℚ)⟩, ⟨(2281437490761/5000000000000 : ℚ),(4562874981523/10000000000000 : ℚ)⟩, ⟨(7935131946471/10000000000000 : ℚ),(991891493309/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-243404516511687/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (87504993246789/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3748615197822489/5256250000000000 : ℚ), (-19762788219071/17500000000000 : ℚ), (-986623775043/633789062500 : ℚ)]
            pairSlope := ![(527327716220547/328515625000000 : ℚ), (18326583620901/8750000000000 : ℚ), (1620412837543/633789062500 : ℚ)]
            pairLower := ![(889/1472 : ℚ), (227/282 : ℚ), (9591/10240 : ℚ)]
            pairUpper := ![(19/22 : ℚ), (11/12 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7158956367989/10000000000000 : ℚ),(715895636799/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8102314189517/10000000000000 : ℚ),(4051157094759/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(102504671681/400000000000 : ℚ),(1281308396013/5000000000000 : ℚ)⟩, ⟨(5566692373071/10000000000000 : ℚ),(347918273317/625000000000 : ℚ)⟩, ⟨(1047448395307/1250000000000 : ℚ),(8379587162457/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-19921396463519/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (35430215051891/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7600111000543811/10512500000000000 : ℚ), (-242309789206003/210000000000000 : ℚ), (-253503050923/158447265625 : ℚ)]
            pairSlope := ![(529180367533939/328515625000000 : ℚ), (9264100188221/4375000000000 : ℚ), (411950316548/158447265625 : ℚ)]
            pairLower := ![(889/1472 : ℚ), (227/282 : ℚ), (9591/10240 : ℚ)]
            pairUpper := ![(19/22 : ℚ), (11/12 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1422956890251/2000000000000 : ℚ),(889348056407/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4026160801351/5000000000000 : ℚ),(8052321602703/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2498810747301/10000000000000 : ℚ),(1249405373651/5000000000000 : ℚ)⟩, ⟨(86041126031/156250000000 : ℚ),(1101326413197/2000000000000 : ℚ)⟩, ⟨(8352198733807/10000000000000 : ℚ),(522012420863/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-214490272244157/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (80807733630909/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-904659899225551/1647500000000000 : ℚ), (-4847982506173147/5098000000000000 : ℚ), (-337770389377/225585937500 : ℚ)]
            pairSlope := ![(14300165574981/10296875000000 : ℚ), (120113994249007/63725000000000 : ℚ), (563356326877/225585937500 : ℚ)]
            pairLower := ![(545/1056 : ℚ), (99/134 : ℚ), (2329/2560 : ℚ)]
            pairUpper := ![(53/64 : ℚ), (239/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98570897171/156250000000 : ℚ),(1261707483789/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7482197558417/10000000000000 : ℚ),(3741098779209/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1676401253943/10000000000000 : ℚ),(209550156743/1250000000000 : ℚ)⟩, ⟨(1104007639171/2500000000000 : ℚ),(883206111337/2000000000000 : ℚ)⟩, ⟨(7746574692491/10000000000000 : ℚ),(1936643673123/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩, ⟨(7052422002009/10000000000000 : ℚ),(705242200201/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-17513852603707/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (163210023560463/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3652544564963847/6590000000000000 : ℚ), (-1543131276609081/1593125000000000 : ℚ), (-277524820543/180468750000 : ℚ)]
            pairSlope := ![(71470027998633/51484375000000 : ℚ), (756657298211473/398281250000000 : ℚ), (457993570543/180468750000 : ℚ)]
            pairLower := ![(545/1056 : ℚ), (99/134 : ℚ), (2329/2560 : ℚ)]
            pairUpper := ![(53/64 : ℚ), (239/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250989471693/2000000000000 : ℚ),(3127473679233/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3709318717283/5000000000000 : ℚ),(7418637434567/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(810932321543/5000000000000 : ℚ),(1621864643087/10000000000000 : ℚ)⟩, ⟨(4349692839503/10000000000000 : ℚ),(271855802469/625000000000 : ℚ)⟩, ⟨(1927508036821/2500000000000 : ℚ),(1542006429457/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩, ⟨(7006961665531/10000000000000 : ℚ),(1751740416383/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-241339929666993/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (435184637788251/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10516493471741/14000000000000 : ℚ), (-1468699393742601/1332500000000000 : ℚ), (-16542908683/10742187500 : ℚ)]
            pairSlope := ![(1584276576621/957031250000 : ℚ), (2749685296126957/1332500000000000 : ℚ), (27285096183/10742187500 : ℚ)]
            pairLower := ![(119/192 : ℚ), (213/268 : ℚ), (4757/5120 : ℚ)]
            pairUpper := ![(7/8 : ℚ), (31/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3549116612749/5000000000000 : ℚ),(7098233225499/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251842961683/312500000000 : ℚ),(8058974773857/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1073553057/3906250000 : ℚ),(2748295825921/10000000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(8199183651921/10000000000000 : ℚ),(4099591825961/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(1558523994821/2000000000000 : ℚ),(3896309987053/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-19749305119507/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (176175697904943/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3810898816927/5000000000000 : ℚ), (-2999950133955927/2665000000000000 : ℚ), (-9349365638/5908203125 : ℚ)]
            pairSlope := ![(259793395113/156250000000 : ℚ), (1389369895455023/666250000000000 : ℚ), (15257568763/5908203125 : ℚ)]
            pairLower := ![(119/192 : ℚ), (213/268 : ℚ), (4757/5120 : ℚ)]
            pairUpper := ![(7/8 : ℚ), (31/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1410664651393/2000000000000 : ℚ),(3526661628483/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4003993134203/5000000000000 : ℚ),(8007986268407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1341670186147/5000000000000 : ℚ),(536668074459/2000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(8169091748439/10000000000000 : ℚ),(204227293711/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(7756711453693/10000000000000 : ℚ),(3878355726847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-145220199195921/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (316064634433497/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7096854286706989/33802500000000000 : ℚ), (-585569067907081/810000000000000 : ℚ), (-2914888855110211/2427500000000000 : ℚ)]
          pairSlope := ![(52266649728631/66020507812500 : ℚ), (32257823753651/20250000000000 : ℚ), (330553802883/151718750000 : ℚ)]
          pairLower := ![(17/52 : ℚ), (13/20 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(2149/3392 : ℚ), (241/296 : ℚ), (2417/2560 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(427118232929/1000000000000 : ℚ),(4271182329291/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1170609757161/2000000000000 : ℚ),(2926524392903/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2916134454379/10000000000000 : ℚ),(145806722719/500000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(428123487063/500000000000 : ℚ),(8562469741261/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-11772384569349/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (126754423160277/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28181120747446661/135210000000000000 : ℚ), (-1780481292894463/2430000000000000 : ℚ), (-5963434513619519/4855000000000000 : ℚ)]
          pairSlope := ![(1645504724257303/2112656250000000 : ℚ), (12133184364121/7593750000000 : ℚ), (4182285166461/1896484375000 : ℚ)]
          pairLower := ![(17/52 : ℚ), (13/20 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(2149/3392 : ℚ), (241/296 : ℚ), (2417/2560 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(821176379/1953125000 : ℚ),(4204423060481/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5761564689103/10000000000000 : ℚ),(360097793069/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2850339378177/10000000000000 : ℚ),(1425169689089/5000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(1707579292983/2000000000000 : ℚ),(2134474116229/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-176805469618617/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (357758128186947/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1271408391959591/3447000000000000 : ℚ), (-585569067907081/810000000000000 : ℚ), (-4088711403659/2734375000000 : ℚ)]
          pairSlope := ![(2365947990400969/2154375000000000 : ℚ), (32257823753651/20250000000000 : ℚ), (6823086403659/2734375000000 : ℚ)]
          pairLower := ![(89/208 : ℚ), (13/20 : ℚ), (349/384 : ℚ)]
          pairUpper := ![(157/212 : ℚ), (241/296 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2600080435567/5000000000000 : ℚ),(1040032174227/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331257526099/500000000000 : ℚ),(6625150521981/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4444493107121/10000000000000 : ℚ),(2222246553561/5000000000000 : ℚ)⟩, ⟨(5740614651513/10000000000000 : ℚ),(2870307325757/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-14385198594079/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (143999001967249/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1274447798728901/3447000000000000 : ℚ), (-1780481292894463/2430000000000000 : ℚ), (-2099599410877/1367187500000 : ℚ)]
          pairSlope := ![(1174620991292021/1077187500000000 : ℚ), (12133184364121/7593750000000 : ℚ), (3466786910877/1367187500000 : ℚ)]
          pairLower := ![(89/208 : ℚ), (13/20 : ℚ), (349/384 : ℚ)]
          pairUpper := ![(157/212 : ℚ), (241/296 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1027514185291/2000000000000 : ℚ),(642196365807/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6545409180329/10000000000000 : ℚ),(654540918033/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(875649738341/2000000000000 : ℚ),(2189124345853/5000000000000 : ℚ)⟩, ⟨(2840957036649/5000000000000 : ℚ),(5681914073299/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (5/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-7400595570737/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (368129083129641/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3493174895101849/8660000000000000 : ℚ), (-6432968579931313/6945000000000000 : ℚ), (-1508752199335703/1130000000000000 : ℚ)]
            pairSlope := ![(1227925731874413/1082500000000000 : ℚ), (643208802703789/347250000000000 : ℚ), (1025669653381/441406250000 : ℚ)]
            pairLower := ![(49/104 : ℚ), (215/292 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(191/264 : ℚ), (32/37 : ℚ), (307/320 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2720807195123/5000000000000 : ℚ),(5441614390247/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6817205243141/10000000000000 : ℚ),(3408602621571/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1310808955899/10000000000000 : ℚ),(13108089559/100000000000 : ℚ)⟩, ⟨(875145247183/2000000000000 : ℚ),(1093931558979/2500000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1043276674799/2500000000000 : ℚ),(4173106699197/10000000000000 : ℚ)⟩, ⟨(1351419814161/2000000000000 : ℚ),(3378549535403/5000000000000 : ℚ)⟩, ⟨(111758016523/125000000000 : ℚ),(8940641321841/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-75328942114143/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (148297940528001/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3505042522783853/8660000000000000 : ℚ), (-4366064396606327/4630000000000000 : ℚ), (-309255509681691/226000000000000 : ℚ)]
            pairSlope := ![(1219952449634061/1082500000000000 : ℚ), (2159867233518737/1157500000000000 : ℚ), (416038629141/176562500000 : ℚ)]
            pairLower := ![(49/104 : ℚ), (215/292 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(191/264 : ℚ), (32/37 : ℚ), (307/320 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5380638722437/10000000000000 : ℚ),(2690319361219/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1348163095709/2000000000000 : ℚ),(3370407739273/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1262401602049/10000000000000 : ℚ),(25248032041/200000000000 : ℚ)⟩, ⟨(861852446843/2000000000000 : ℚ),(538657779277/1250000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2053056802929/5000000000000 : ℚ),(4106113605859/10000000000000 : ℚ)⟩, ⟨(3354113105363/5000000000000 : ℚ),(6708226210727/10000000000000 : ℚ)⟩, ⟨(2230530164861/2500000000000 : ℚ),(1784424131889/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-210801093663033/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (79929819182259/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-901479432144849/1592656250000000 : ℚ), (-6432968579931313/6945000000000000 : ℚ), (-333934990779/214843750000 : ℚ)]
            pairSlope := ![(4429796597713773/3185312500000000 : ℚ), (643208802703789/347250000000000 : ℚ), (548778740779/214843750000 : ℚ)]
            pairLower := ![(229/416 : ℚ), (215/292 : ℚ), (479/512 : ℚ)]
            pairUpper := ![(79/99 : ℚ), (32/37 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3100016083279/5000000000000 : ℚ),(6200032166559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3700454591771/5000000000000 : ℚ),(7400909183543/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(99763990873/500000000000 : ℚ),(1995279817461/10000000000000 : ℚ)⟩, ⟨(875145247183/2000000000000 : ℚ),(1093931558979/2500000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5437235215839/10000000000000 : ℚ),(33982720099/62500000000 : ℚ)⟩, ⟨(1351419814161/2000000000000 : ℚ),(3378549535403/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-3441417898241/3200000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (161385012134973/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-29119954039452589/50965000000000000 : ℚ), (-4366064396606327/4630000000000000 : ℚ), (-17159773503/10742187500 : ℚ)]
            pairSlope := ![(4426796153795301/3185312500000000 : ℚ), (2159867233518737/1157500000000000 : ℚ), (27901961003/10742187500 : ℚ)]
            pairLower := ![(229/416 : ℚ), (215/292 : ℚ), (479/512 : ℚ)]
            pairUpper := ![(79/99 : ℚ), (32/37 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(384086819/625000000 : ℚ),(6145389104001/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7335682369771/10000000000000 : ℚ),(1833920592443/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(968302206617/5000000000000 : ℚ),(387320882647/2000000000000 : ℚ)⟩, ⟨(861852446843/2000000000000 : ℚ),(538657779277/1250000000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5376228464357/10000000000000 : ℚ),(2688114232179/5000000000000 : ℚ)⟩, ⟨(3354113105363/5000000000000 : ℚ),(6708226210727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-180521077174227/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (362473668376497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1506714631102733/3565000000000000 : ℚ), (-674265707370271/751000000000000 : ℚ), (-1208348119468011/932500000000000 : ℚ)]
            pairSlope := ![(51988305924567/44562500000000 : ℚ), (341186649323721/187750000000000 : ℚ), (6647971854603/2914062500000 : ℚ)]
            pairLower := ![(77/160 : ℚ), (29/40 : ℚ), (329/384 : ℚ)]
            pairUpper := ![(311/424 : ℚ), (121/141 : ℚ), (1221/1280 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5309443446299/10000000000000 : ℚ),(53094434463/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1342495068061/2000000000000 : ℚ),(3356237670153/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(34700921949/250000000000 : ℚ),(1388036877961/10000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(6587712214501/10000000000000 : ℚ),(3293856107251/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4330771175577/10000000000000 : ℚ),(2165385587789/5000000000000 : ℚ)⟩, ⟨(6616508818829/10000000000000 : ℚ),(661650881883/1000000000000 : ℚ)⟩, ⟨(4401851416351/5000000000000 : ℚ),(8803702832703/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-73465823270893/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (145953226078231/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3026173462521691/7130000000000000 : ℚ), (-857563801510203/938750000000000 : ℚ), (-4950925942098983/3730000000000000 : ℚ)]
            pairSlope := ![(51692296143331/44562500000000 : ℚ), (268372676979/146679687500 : ℚ), (6737893669017/2914062500000 : ℚ)]
            pairLower := ![(77/160 : ℚ), (29/40 : ℚ), (329/384 : ℚ)]
            pairUpper := ![(311/424 : ℚ), (121/141 : ℚ), (1221/1280 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2623779402531/5000000000000 : ℚ),(5247558805063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(663423754901/1000000000000 : ℚ),(6634237549011/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1338195428491/10000000000000 : ℚ),(334548857123/2500000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(3268495238949/5000000000000 : ℚ),(6536990477899/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(266510903467/625000000000 : ℚ),(4264174455473/10000000000000 : ℚ)⟩, ⟨(262643828207/400000000000 : ℚ),(820761963147/1250000000000 : ℚ)⟩, ⟨(8782955034237/10000000000000 : ℚ),(4391477517119/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-209166306312603/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (397694856018087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25005055513924747/41670000000000000 : ℚ), (-674265707370271/751000000000000 : ℚ), (-3305169046391/2148437500000 : ℚ)]
            pairSlope := ![(18757737534943/13021875000000 : ℚ), (341186649323721/187750000000000 : ℚ), (5453606546391/2148437500000 : ℚ)]
            pairLower := ![(181/320 : ℚ), (29/40 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(43/53 : ℚ), (121/141 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6151950185663/10000000000000 : ℚ),(96124221651/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(736471955589/1000000000000 : ℚ),(7364719555891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(536744025937/2500000000000 : ℚ),(2146976103749/10000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(4091065575601/5000000000000 : ℚ),(8182131151203/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2843085932529/5000000000000 : ℚ),(5686171865059/10000000000000 : ℚ)⟩, ⟨(6616508818829/10000000000000 : ℚ),(661650881883/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-85355925498883/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (160572705341301/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1684505042720957/2778000000000000 : ℚ), (-857563801510203/938750000000000 : ℚ), (-3396199887029/2148437500000 : ℚ)]
            pairSlope := ![(31273229183417/21703125000000 : ℚ), (268372676979/146679687500 : ℚ), (5544637387029/2148437500000 : ℚ)]
            pairLower := ![(181/320 : ℚ), (29/40 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(43/53 : ℚ), (121/141 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6096851821347/10000000000000 : ℚ),(1524212955337/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1459751866739/2000000000000 : ℚ),(114043114589/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(104333468351/500000000000 : ℚ),(2086669367021/10000000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1018973442207/1250000000000 : ℚ),(8151787537657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2813517467477/5000000000000 : ℚ),(1125406986991/2000000000000 : ℚ)⟩, ⟨(262643828207/400000000000 : ℚ),(820761963147/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 0 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (1/8 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-1310062764669/1600000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (340899908871087/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16278671889350153/50690000000000000 : ℚ), (-138879623210873/156250000000000 : ℚ), (-210260596901163/190000000000000 : ℚ)]
          pairSlope := ![(201255045994121/198007812500000 : ℚ), (8843945011533/4882812500000 : ℚ), (1539119710673/742187500000 : ℚ)]
          pairLower := ![(337/848 : ℚ), (17/24 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(643/896 : ℚ), (223/256 : ℚ), (119/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2408203611523/5000000000000 : ℚ),(4816407223047/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(631296127539/1000000000000 : ℚ),(6312961275391/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(413906203569/5000000000000 : ℚ),(827812407139/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1020652748661/2500000000000 : ℚ),(816522198929/2000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-66523599213551/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (27403769473509/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1526263960798919/4752187500000000 : ℚ), (-1130338356854499/1250000000000000 : ℚ), (-107383984444423/95000000000000 : ℚ)]
          pairSlope := ![(239291666469653/237609375000000 : ℚ), (8903943031713/4882812500000 : ℚ), (1555672453821/742187500000 : ℚ)]
          pairLower := ![(337/848 : ℚ), (17/24 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(643/896 : ℚ), (223/256 : ℚ), (119/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4751685658109/10000000000000 : ℚ),(475168565811/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6228129425797/10000000000000 : ℚ),(3114064712899/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(158097000139/2000000000000 : ℚ),(98810625087/1250000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(401544007441/1000000000000 : ℚ),(4015440074411/10000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩] }
      )
      (.split 1 (7/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-201602027677989/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (388577719041219/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3793461628573357/7218750000000000 : ℚ), (-2675807475992769/2495000000000000 : ℚ), (-37483323582096133/29765000000000000 : ℚ)]
            pairSlope := ![(2407643533546901/1804687500000000 : ℚ), (316446770094653/155937500000000 : ℚ), (26065394157539/11626953125000 : ℚ)]
            pairLower := ![(893/1696 : ℚ), (199/254 : ℚ), (4317/5120 : ℚ)]
            pairUpper := ![(41/52 : ℚ), (29/32 : ℚ), (167/176 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482367850573/2500000000000 : ℚ),(5929471402293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1798970921487/2500000000000 : ℚ),(7195883685949/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(884747112541/5000000000000 : ℚ),(1769494225083/10000000000000 : ℚ)⟩, ⟨(5174307939961/10000000000000 : ℚ),(2587153969981/5000000000000 : ℚ)⟩, ⟨(1577257660587/2500000000000 : ℚ),(6309030642349/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5263897031391/10000000000000 : ℚ),(164496782231/312500000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(8678611929397/10000000000000 : ℚ),(4339305964699/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-82213020925151/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (156784601984879/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2039780951308279/3850000000000000 : ℚ), (-1365720327126449/1247500000000000 : ℚ), (-76750042065582807/59530000000000000 : ℚ)]
            pairSlope := ![(40054670265051/30078125000000 : ℚ), (319635882955937/155937500000000 : ℚ), (26404611725921/11626953125000 : ℚ)]
            pairLower := ![(893/1696 : ℚ), (199/254 : ℚ), (4317/5120 : ℚ)]
            pairUpper := ![(41/52 : ℚ), (29/32 : ℚ), (167/176 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5872358637509/10000000000000 : ℚ),(587235863751/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3563286408747/5000000000000 : ℚ),(1425314563499/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(428410827829/2500000000000 : ℚ),(1713643311317/10000000000000 : ℚ)⟩, ⟨(5111557369091/10000000000000 : ℚ),(1277889342273/2500000000000 : ℚ)⟩, ⟨(6255445448549/10000000000000 : ℚ),(125108908971/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(650214161357/1250000000000 : ℚ),(5201713290857/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(216396617409/250000000000 : ℚ),(8655864696361/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-39226763668853/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (381907861055037/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-35666242816894829/65830000000000000 : ℚ), (-80573992126939/77500000000000 : ℚ), (-82312253114947/67500000000000 : ℚ)]
            pairSlope := ![(1397185570227643/1028593750000000 : ℚ), (7715877566619/3875000000000 : ℚ), (4636916990761/2109375000000 : ℚ)]
            pairLower := ![(1933/3616 : ℚ), (37/48 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(89/112 : ℚ), (9/10 : ℚ), (83/88 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2884320858003/5000000000000 : ℚ),(5768641716007/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1414473559463/2000000000000 : ℚ),(1768091949329/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(921678106379/5000000000000 : ℚ),(1843356212759/10000000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(336003943169/625000000000 : ℚ),(1075212618141/2000000000000 : ℚ)⟩, ⟨(7524103751251/10000000000000 : ℚ),(1881025937813/2500000000000 : ℚ)⟩, ⟨(8539012211019/10000000000000 : ℚ),(426950610551/500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-3197694939671/3200000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (154014976967313/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8994513362228249/16457500000000000 : ℚ), (-164406471862057/155000000000000 : ℚ), (-4491820716979/3600000000000 : ℚ)]
            pairSlope := ![(1395364592002493/1028593750000000 : ℚ), (1557873995937/775000000000 : ℚ), (782433732773/351562500000 : ℚ)]
            pairLower := ![(1933/3616 : ℚ), (37/48 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(89/112 : ℚ), (9/10 : ℚ), (83/88 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45681356281/80000000000 : ℚ),(2855084767563/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7000680771241/10000000000000 : ℚ),(3500340385621/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1786526401409/10000000000000 : ℚ),(178652640141/1000000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1062925807211/2000000000000 : ℚ),(664328629507/1250000000000 : ℚ)⟩, ⟨(299382832017/400000000000 : ℚ),(3742285400213/5000000000000 : ℚ)⟩, ⟨(2128518426959/2500000000000 : ℚ),(8514073707837/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-210738069001319/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (399573859910283/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11313597343232941/18940000000000000 : ℚ), (-138879623210873/156250000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(866038131602259/591875000000000 : ℚ), (8843945011533/4882812500000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(905/1696 : ℚ), (17/24 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(191/224 : ℚ), (223/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6198178500037/10000000000000 : ℚ),(3099089250019/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(924939490533/1250000000000 : ℚ),(1479903184853/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(183443097277/1000000000000 : ℚ),(1834430972771/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1625775036457/2500000000000 : ℚ),(6503100145829/10000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-86009248570781/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (161353737086421/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5718583672393789/9470000000000000 : ℚ), (-1130338356854499/1250000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(43349204979283/29593750000000 : ℚ), (8903943031713/4882812500000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(905/1696 : ℚ), (17/24 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(191/224 : ℚ), (223/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3071758877527/5000000000000 : ℚ),(1228703551011/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1466852155331/2000000000000 : ℚ),(458391298541/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(888858265681/5000000000000 : ℚ),(1777716531363/10000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-238263780948419/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (431683842167037/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1223849473148533/1539250000000000 : ℚ), (-136448517614501/130000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
          pairSlope := ![(82507138072653/48101562500000 : ℚ), (4070805343083/2031250000000 : ℚ), (2154241993759/859375000000 : ℚ)]
          pairLower := ![(2149/3392 : ℚ), (37/48 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(25/28 : ℚ), (29/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7007758263187/10000000000000 : ℚ),(1751939565797/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1598829045063/2000000000000 : ℚ),(1998536306329/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2916134454379/10000000000000 : ℚ),(145806722719/500000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7363958609239/10000000000000 : ℚ),(184098965231/250000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-3898589359309/3200000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (174716961523533/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12430726130833929/15392500000000000 : ℚ), (-27846769062581/26000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
          pairSlope := ![(829557825957007/481015625000000 : ℚ), (513798975861/253906250000 : ℚ), (1094706239007/429687500000 : ℚ)]
          pairLower := ![(2149/3392 : ℚ), (37/48 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(25/28 : ℚ), (29/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139235334261/200000000000 : ℚ),(6961766713051/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7941680069251/10000000000000 : ℚ),(1985420017313/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2850339378177/10000000000000 : ℚ),(1425169689089/5000000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7322349221611/10000000000000 : ℚ),(1830587305403/2500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-135213798130733/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (302171567540391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-684105895356111/2830000000000000 : ℚ), (-9947755877950527/15230000000000000 : ℚ), (-8369953908979589/7570000000000000 : ℚ)]
          pairSlope := ![(15158687852699/17687500000000 : ℚ), (89152503323521/59492187500000 : ℚ), (3064270744899/1478515625000 : ℚ)]
          pairLower := ![(163/464 : ℚ), (79/128 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (213/268 : ℚ), (4757/5120 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(497109551951/1250000000000 : ℚ),(3976876415609/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2797884884633/5000000000000 : ℚ),(5595769769267/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(74168244099/1250000000000 : ℚ),(593345952793/10000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(8199183651921/10000000000000 : ℚ),(4099591825961/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-54733628953329/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (121022642495007/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-680733272692191/2830000000000000 : ℚ), (-2516053079314713/3807500000000000 : ℚ), (-4274616534746869/3785000000000000 : ℚ)]
          pairSlope := ![(37366088646977/44218750000000 : ℚ), (178530285283679/118984375000000 : ℚ), (1548584772237/739257812500 : ℚ)]
          pairLower := ![(163/464 : ℚ), (79/128 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (213/268 : ℚ), (4757/5120 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977386231309/2500000000000 : ℚ),(3909544925237/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2750514602159/5000000000000 : ℚ),(5501029204319/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(281553849747/5000000000000 : ℚ),(112621539899/2000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(8169091748439/10000000000000 : ℚ),(204227293711/250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-34594276730259/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (352853582365089/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3697054261079707/8530000000000000 : ℚ), (-9947755877950527/15230000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(321131090788743/266562500000000 : ℚ), (89152503323521/59492187500000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(431/928 : ℚ), (79/128 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(37/48 : ℚ), (213/268 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5087393636801/10000000000000 : ℚ),(2543696818401/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6534325599353/10000000000000 : ℚ),(3267162799677/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1260982599289/10000000000000 : ℚ),(126098259929/1000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(2689248838621/5000000000000 : ℚ),(5378497677243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-14067538174317/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (141967253501293/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-743213194786331/1706000000000000 : ℚ), (-2516053079314713/3807500000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(319687594694781/266562500000000 : ℚ), (178530285283679/118984375000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(431/928 : ℚ), (79/128 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(37/48 : ℚ), (213/268 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251206038827/500000000000 : ℚ),(5024120776541/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6453056977331/10000000000000 : ℚ),(1613264244333/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1213544086567/10000000000000 : ℚ),(151693010821/1250000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(5317080381779/10000000000000 : ℚ),(265854019089/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-34782050115713/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (354058268171877/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-269158096930767/602500000000000 : ℚ), (-21979972379600661/25990000000000000 : ℚ), (-118268707994089/96250000000000 : ℚ)]
          pairSlope := ![(91041520664921/75312500000000 : ℚ), (178052842165181/101523437500000 : ℚ), (2658307718093/1203125000000 : ℚ)]
          pairLower := ![(455/928 : ℚ), (179/256 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(3/4 : ℚ), (57/67 : ℚ), (607/640 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1278751842489/2500000000000 : ℚ),(5115007369957/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262265383831/400000000000 : ℚ),(102447415559/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(729829207223/5000000000000 : ℚ),(1459658414447/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1615846685351/2500000000000 : ℚ),(1292677348281/2000000000000 : ℚ)⟩, ⟨(4334046239803/5000000000000 : ℚ),(8668092479607/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-70726564601109/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (142466228000393/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1082314937690727/2410000000000000 : ℚ), (-22340684130301093/25990000000000000 : ℚ), (-968242116366187/770000000000000 : ℚ)]
          pairSlope := ![(11327345497719/9414062500000 : ℚ), (35817641751243/20304687500000 : ℚ), (672949288307/300781250000 : ℚ)]
          pairLower := ![(455/928 : ℚ), (179/256 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(3/4 : ℚ), (57/67 : ℚ), (607/640 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2525948735753/5000000000000 : ℚ),(5051897471507/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6475737636381/10000000000000 : ℚ),(3237868818191/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(88034808437/625000000000 : ℚ),(1408556934993/10000000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1602839934763/2500000000000 : ℚ),(6411359739053/10000000000000 : ℚ)⟩, ⟨(2161294661179/2500000000000 : ℚ),(8645178644717/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-41345826085313/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (394770896351937/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1818312668706797/2830000000000000 : ℚ), (-21979972379600661/25990000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
          pairSlope := ![(332636002724007/221093750000000 : ℚ), (178052842165181/101523437500000 : ℚ), (2154241993759/859375000000 : ℚ)]
          pairLower := ![(1075/1856 : ℚ), (179/256 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(5/6 : ℚ), (57/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1520067135489/2500000000000 : ℚ),(6080268541957/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1462114430933/2000000000000 : ℚ),(3655286077333/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(457796349291/2000000000000 : ℚ),(286122718307/1250000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩, ⟨(1615846685351/2500000000000 : ℚ),(1292677348281/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-84343062482963/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (159357540530947/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1839752175386483/2830000000000000 : ℚ), (-22340684130301093/25990000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
          pairSlope := ![(333174327449421/221093750000000 : ℚ), (35817641751243/20304687500000 : ℚ), (1094706239007/429687500000 : ℚ)]
          pairLower := ![(1075/1856 : ℚ), (179/256 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(5/6 : ℚ), (57/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6024504463067/10000000000000 : ℚ),(1506126115767/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1810881142397/2500000000000 : ℚ),(7243524569589/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2227326345243/10000000000000 : ℚ),(556831586311/2500000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩, ⟨(1602839934763/2500000000000 : ℚ),(6411359739053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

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
      (∀ i, u i ∈ Set.Icc ((![0,1/4,-1/4,0] : Fin 4 → ℝ) i) ((![1/4,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/4,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1/2,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/4,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1/2,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart019
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![7/8,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,1/4,-1/4,0] : Fin 4 → ℝ) i) ((![1/4,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart011.checkedPacket, HlawkaHalfFarEta12CoverPart019.checkedPacket⟩

#print axioms solution
