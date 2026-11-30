-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_001
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:40:07.035797+00:00
-- url     : https://prove2.me/submissions/e7e6a93f-fc9b-4736-9ec9-446a64282197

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
namespace HlawkaHalfFarEta12CoverPart003
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (1/8 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-15350228750453/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (76791417028443/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(65596134564341/2130000000000000 : ℚ), (-989200097803429/13430000000000000 : ℚ), (-617400479539217/2655000000000000 : ℚ)]
            pairSlope := ![(-344454079727/5546875000000 : ℚ), (250150977737941/419687500000000 : ℚ), (4530035775991/5185546875000 : ℚ)]
            pairLower := ![(-1/3 : ℚ), (3/23 : ℚ), (7/22 : ℚ)]
            pairUpper := ![(85/384 : ℚ), (73/112 : ℚ), (89/128 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112869329047/2500000000000 : ℚ),(451477316189/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44439477447/312500000000 : ℚ),(284412655661/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩, ⟨(2044241661/500000000000 : ℚ),(40884833221/10000000000000 : ℚ)⟩, ⟨(454175256169/10000000000000 : ℚ),(45417525617/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(170504872241/10000000000000 : ℚ),(85252436121/5000000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-5968288675647/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (29541153773461/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(61671523463969/2130000000000000 : ℚ), (-19468951950097/268600000000000 : ℚ), (-1229304949033793/5310000000000000 : ℚ)]
            pairSlope := ![(-6586264549/110937500000 : ℚ), (490206270850919/839375000000000 : ℚ), (17887908719549/20742187500000 : ℚ)]
            pairLower := ![(-1/3 : ℚ), (3/23 : ℚ), (7/22 : ℚ)]
            pairUpper := ![(85/384 : ℚ), (73/112 : ℚ), (89/128 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(426306333973/10000000000000 : ℚ),(213153166987/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53711188679/400000000000 : ℚ),(83923732311/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩, ⟨(36925969057/10000000000000 : ℚ),(18462984529/5000000000000 : ℚ)⟩, ⟨(21445058837/500000000000 : ℚ),(428901176741/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(79060796081/5000000000000 : ℚ),(158121592163/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-34740122890159/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (128425924078713/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(31230922699209/1070000000000000 : ℚ), (-989200097803429/13430000000000000 : ℚ), (-526022484933443/1085000000000000 : ℚ)]
            pairSlope := ![(2132936438127/16718750000000 : ℚ), (250150977737941/419687500000000 : ℚ), (43676855922183/33906250000000 : ℚ)]
            pairLower := ![(-1/6 : ℚ), (3/23 : ℚ), (43/88 : ℚ)]
            pairUpper := ![(25/64 : ℚ), (73/112 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1021768320297/10000000000000 : ℚ),(510884160149/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2378257853309/10000000000000 : ℚ),(237825785331/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(2044241661/500000000000 : ℚ),(40884833221/10000000000000 : ℚ)⟩, ⟨(1446310753537/10000000000000 : ℚ),(723155376769/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-548523369367/3200000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (50157547721963/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3695073168173/133750000000000 : ℚ), (-19468951950097/268600000000000 : ℚ), (-529774170268263/1085000000000000 : ℚ)]
            pairSlope := ![(1022232190521/8359375000000 : ℚ), (490206270850919/839375000000000 : ℚ), (43563793622283/33906250000000 : ℚ)]
            pairLower := ![(-1/6 : ℚ), (3/23 : ℚ), (43/88 : ℚ)]
            pairUpper := ![(25/64 : ℚ), (73/112 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39180240669/400000000000 : ℚ),(489753008363/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142493033301/625000000000 : ℚ),(2279888532817/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(36925969057/10000000000000 : ℚ),(18462984529/5000000000000 : ℚ)⟩, ⟨(1395439153817/10000000000000 : ℚ),(697719576909/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-9189725271831/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (55593426292227/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(478523539492199/8310000000000000 : ℚ), (3060627056337/167000000000000 : ℚ), (-110180770682131/377500000000000 : ℚ)]
          pairSlope := ![(-922374353497/8115234375000 : ℚ), (11767201277247/52187500000000 : ℚ), (4936000469123/4718750000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-1/13 : ℚ), (13/40 : ℚ)]
          pairUpper := ![(313/1184 : ℚ), (11/24 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54057207481/2000000000000 : ℚ),(135143018703/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10295078943/100000000000 : ℚ),(1029507894301/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(480933550067/10000000000000 : ℚ),(120233387517/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(34421526639/1250000000000 : ℚ),(275372213113/10000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-3539250836867/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (21184199537831/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(91148610440651/1662000000000000 : ℚ), (7330001194449/417500000000000 : ℚ), (-220532621223867/755000000000000 : ℚ)]
          pairSlope := ![(-28564011756787/259687500000000 : ℚ), (9059912159259/41750000000000 : ℚ), (4901131885341/4718750000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-1/13 : ℚ), (13/40 : ℚ)]
          pairUpper := ![(313/1184 : ℚ), (11/24 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252803631203/10000000000000 : ℚ),(63200907801/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96291816081/1000000000000 : ℚ),(962918160811/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(454652143229/10000000000000 : ℚ),(45465214323/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(257649762631/10000000000000 : ℚ),(32206220329/1250000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/8 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-4321554122809/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (34571432651391/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(290058464922077/10886000000000000 : ℚ), (21305315452619/305000000000000 : ℚ), (-8418921767338723/127370000000000000 : ℚ)]
            pairSlope := ![(-10174549553157/1063085937500000 : ℚ), (176024733629/953125000000 : ℚ), (6449664869417/12438476562500 : ℚ)]
            pairLower := ![(-10/37 : ℚ), (-1/4 : ℚ), (3/22 : ℚ)]
            pairUpper := ![(355/1408 : ℚ), (41/80 : ℚ), (1507/2560 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63552266511/5000000000000 : ℚ),(127104533023/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(320105857883/5000000000000 : ℚ),(640211715767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146158928109/5000000000000 : ℚ),(292317856219/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2304921579/500000000000 : ℚ),(46098431581/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60580017429/2500000000000 : ℚ),(242320069717/10000000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(298928888921/1250000000000 : ℚ),(2391431111369/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-1641273457457/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (519634719263/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(678119601827553/27215000000000000 : ℚ), (40878923650581/610000000000000 : ℚ), (-8251275664205601/127370000000000000 : ℚ)]
            pairSlope := ![(-19380880456707/2126171875000000 : ℚ), (136998503171/762500000000 : ℚ), (25158940056173/49753906250000 : ℚ)]
            pairLower := ![(-10/37 : ℚ), (-1/4 : ℚ), (3/22 : ℚ)]
            pairUpper := ![(355/1408 : ℚ), (41/80 : ℚ), (1507/2560 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29308454597/2500000000000 : ℚ),(117233818389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(295246999581/5000000000000 : ℚ),(590493999163/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(273807448853/10000000000000 : ℚ),(136903724427/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(20863688143/5000000000000 : ℚ),(41727376287/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7068393061/312500000000 : ℚ),(226188577953/10000000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(2328903745029/10000000000000 : ℚ),(232890374503/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-19162907964311/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (17660594848527/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(410676274288139/22375000000000000 : ℚ), (21305315452619/305000000000000 : ℚ), (-984487477359963/3506000000000000 : ℚ)]
            pairSlope := ![(67457453056521/349609375000000 : ℚ), (176024733629/953125000000 : ℚ), (6620428606671/6847656250000 : ℚ)]
            pairLower := ![(-13/148 : ℚ), (-1/4 : ℚ), (31/88 : ℚ)]
            pairUpper := ![(301/704 : ℚ), (41/80 : ℚ), (929/1280 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4508919521/80000000000 : ℚ),(281807470063/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(204405032969/1250000000000 : ℚ),(1635240263753/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14058546433/10000000000000 : ℚ),(7029273217/5000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(18682000537/312500000000 : ℚ),(119564803437/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1008517313851/10000000000000 : ℚ),(252129328463/2500000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(84179337871/200000000000 : ℚ),(4208966893551/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-7481360436267/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (34109417203191/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(235015216099577/13425000000000000 : ℚ), (40878923650581/610000000000000 : ℚ), (-14745955605472229/52590000000000000 : ℚ)]
            pairSlope := ![(77665425310891/419531250000000 : ℚ), (136998503171/762500000000 : ℚ), (9830199036757/10271484375000 : ℚ)]
            pairLower := ![(-13/148 : ℚ), (-1/4 : ℚ), (31/88 : ℚ)]
            pairUpper := ![(301/704 : ℚ), (41/80 : ℚ), (929/1280 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534382888303/10000000000000 : ℚ),(33398930519/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155042805469/1000000000000 : ℚ),(1550428054691/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2489742869/2000000000000 : ℚ),(6224357173/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(35464784643/625000000000 : ℚ),(567436554289/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96656941841/1000000000000 : ℚ),(966569418411/10000000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(1035513596459/2500000000000 : ℚ),(4142054385837/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-857023276973/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (12482736226623/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(223855305160137/8831875000000000 : ℚ), (90460252292621/1595000000000000 : ℚ), (-53076347820653/710000000000000 : ℚ)]
            pairSlope := ![(-31558469775987/275996093750000 : ℚ), (-5489505390729/79750000000000 : ℚ), (477582486293/887500000000 : ℚ)]
            pairLower := ![(-7/19 : ℚ), (-2/5 : ℚ), (3/20 : ℚ)]
            pairUpper := ![(225/1408 : ℚ), (27/92 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3150820871/1250000000000 : ℚ),(25206566969/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115580890987/5000000000000 : ℚ),(9246471279/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(70740093731/10000000000000 : ℚ),(17685023433/2500000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-315879629251/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (4552171315571/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(845031062530609/35327500000000000 : ℚ), (85916363793893/1595000000000000 : ℚ), (-10415536058651/142000000000000 : ℚ)]
            pairSlope := ![(-60330761756441/551992187500000 : ℚ), (-663163136067/9968750000000 : ℚ), (2330337957961/4437500000000 : ℚ)]
            pairLower := ![(-7/19 : ℚ), (-2/5 : ℚ), (3/20 : ℚ)]
            pairUpper := ![(225/1408 : ℚ), (27/92 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22562830659/10000000000000 : ℚ),(1128141533/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10345843899/500000000000 : ℚ),(206916877981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12908465541/2000000000000 : ℚ),(32271163853/5000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-7156564550943/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (47494898417007/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(126302436553367/4702000000000000 : ℚ), (90460252292621/1595000000000000 : ℚ), (-257786424415263/880000000000000 : ℚ)]
            pairSlope := ![(20886792012383/367343750000000 : ℚ), (-5489505390729/79750000000000 : ℚ), (10849007582931/11000000000000 : ℚ)]
            pairLower := ![(-4/19 : ℚ), (-2/5 : ℚ), (29/80 : ℚ)]
            pairUpper := ![(223/704 : ℚ), (27/92 : ℚ), (35/48 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210487192673/10000000000000 : ℚ),(105243596337/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87953515587/1000000000000 : ℚ),(879535155871/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(322924974373/5000000000000 : ℚ),(645849948747/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(448721574153/10000000000000 : ℚ),(224360787077/5000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-2743483389903/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (720583808131/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(18506915538197/734687500000000 : ℚ), (85916363793893/1595000000000000 : ℚ), (-16097983717263/55000000000000 : ℚ)]
            pairSlope := ![(19918110197821/367343750000000 : ℚ), (-663163136067/9968750000000 : ℚ), (1343064070773/1375000000000 : ℚ)]
            pairLower := ![(-4/19 : ℚ), (-2/5 : ℚ), (29/80 : ℚ)]
            pairUpper := ![(223/704 : ℚ), (27/92 : ℚ), (35/48 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195963099277/10000000000000 : ℚ),(97981549639/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25588913641/312500000000 : ℚ),(818845236513/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(15347478677/250000000000 : ℚ),(613899147081/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(211828097203/5000000000000 : ℚ),(423656194407/10000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-23392936664157/200000000000000 : ℚ), (-17/10 : ℚ), (-41455728043817/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (100118871964377/200000000000000 : ℚ), (27/10 : ℚ), (143541931515003/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4837940185469/310000000000000 : ℚ), (-642299698133323/2825000000000000 : ℚ), (-305812732092923/750000000000000 : ℚ)]
          pairSlope := ![(418112820729/2421875000000 : ℚ), (635013565548467/706250000000000 : ℚ), (13683401821727/11718750000000 : ℚ)]
          pairLower := ![(-1/12 : ℚ), (27/92 : ℚ), (157/352 : ℚ)]
          pairUpper := ![(77/192 : ℚ), (41/56 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(609643059467/5000000000000 : ℚ),(243857223787/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(74162127381/400000000000 : ℚ),(927026592263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166136494809/625000000000 : ℚ),(531636783389/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6097904801/5000000000000 : ℚ),(12195809603/10000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(282620642121/2500000000000 : ℚ),(226096513697/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(42421072553/500000000000 : ℚ),(848421451061/10000000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-1833319008071/16000000000000 : ℚ), (-7/4 : ℚ), (-16417600951021/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (38816739298601/80000000000000 : ℚ), (11/4 : ℚ), (56244976158657/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2759579771341/186000000000000 : ℚ), (-639937694890507/2825000000000000 : ℚ), (-230323719484813/562500000000000 : ℚ)]
          pairSlope := ![(799762882901/4843750000000 : ℚ), (313888532989969/353125000000000 : ℚ), (40832759711623/35156250000000 : ℚ)]
          pairLower := ![(-1/12 : ℚ), (27/92 : ℚ), (157/352 : ℚ)]
          pairUpper := ![(77/192 : ℚ), (41/56 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(586342891107/5000000000000 : ℚ),(234537156443/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(352879448169/2000000000000 : ℚ),(882198620423/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2556589825393/10000000000000 : ℚ),(1278294912697/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(217150940777/2000000000000 : ℚ),(542877351943/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(810533772473/10000000000000 : ℚ),(405266886237/5000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-66897336702013/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (38802625023051/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4444130718231/230000000000000 : ℚ), (-642299698133323/2825000000000000 : ℚ), (-2414875906163663/3650000000000000 : ℚ)]
          pairSlope := ![(542757965523/1437500000000 : ℚ), (635013565548467/706250000000000 : ℚ), (43722179505631/28515625000000 : ℚ)]
          pairLower := ![(5/96 : ℚ), (27/92 : ℚ), (823/1408 : ℚ)]
          pairUpper := ![(17/32 : ℚ), (41/56 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3842907669/19531250000 : ℚ),(1967568726529/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1796417825141/5000000000000 : ℚ),(3592835650283/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3428362077/10000000000000 : ℚ),(1714181039/5000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(2346131697467/10000000000000 : ℚ),(586532924367/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-26728991612747/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (76698109654859/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1726026117637/92000000000000 : ℚ), (-639937694890507/2825000000000000 : ℚ), (-2444708187810227/3650000000000000 : ℚ)]
          pairSlope := ![(5259704764203/14375000000000 : ℚ), (313888532989969/353125000000000 : ℚ), (21908850971667/14257812500000 : ℚ)]
          pairLower := ![(5/96 : ℚ), (27/92 : ℚ), (823/1408 : ℚ)]
          pairUpper := ![(17/32 : ℚ), (41/56 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1909213686623/10000000000000 : ℚ),(59662927707/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108946178487/312500000000 : ℚ),(697255542317/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2957478669/10000000000000 : ℚ),(295747867/1000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(1141989867179/5000000000000 : ℚ),(2283979734359/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-24407062394023/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (102830158307709/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1196910870434063/48990000000000000 : ℚ), (-4699171400497/95000000000000 : ℚ), (-1079324581065823/2360000000000000 : ℚ)]
          pairSlope := ![(9307303023061/95683593750000 : ℚ), (5045414112201/11875000000000 : ℚ), (4689135425439/3687500000000 : ℚ)]
          pairLower := ![(-43/256 : ℚ), (1/8 : ℚ), (289/640 : ℚ)]
          pairUpper := ![(827/2368 : ℚ), (25/48 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(717854776293/10000000000000 : ℚ),(358927388147/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1904262190883/10000000000000 : ℚ),(476065547721/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1168794732567/10000000000000 : ℚ),(146099341571/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(146007209147/2500000000000 : ℚ),(584028836589/10000000000000 : ℚ)⟩, ⟨(859125652649/5000000000000 : ℚ),(1718251305299/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-9571502618787/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (39899267061577/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(375484164805511/16330000000000000 : ℚ), (-9157486941151/190000000000000 : ℚ), (-1086555378455113/2360000000000000 : ℚ)]
          pairSlope := ![(5920961829837/63789062500000 : ℚ), (195631794987/475000000000 : ℚ), (4676958414573/3687500000000 : ℚ)]
          pairLower := ![(-43/256 : ℚ), (1/8 : ℚ), (289/640 : ℚ)]
          pairUpper := ![(827/2368 : ℚ), (25/48 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(683678758483/10000000000000 : ℚ),(170919689621/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1813603048253/10000000000000 : ℚ),(906801524127/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(561622041009/5000000000000 : ℚ),(1123244082019/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(277051487321/5000000000000 : ℚ),(554102974643/10000000000000 : ℚ)⟩, ⟨(332622494889/2000000000000 : ℚ),(831556237223/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-40144063274063/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (140665349628297/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(133872234366323/17706000000000000 : ℚ), (-52677039558951/446000000000000 : ℚ), (-2366803523649811/4210000000000000 : ℚ)]
          pairSlope := ![(15537894737/69164062500 : ℚ), (20992414391559/34843750000000 : ℚ), (2327727787163/1644531250000 : ℚ)]
          pairLower := ![(-17/512 : ℚ), (47/208 : ℚ), (659/1280 : ℚ)]
          pairUpper := ![(257/592 : ℚ), (7/12 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1180707743353/10000000000000 : ℚ),(590353871677/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520982776401/2000000000000 : ℚ),(1302456941003/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(508338727/5000000000000 : ℚ),(203335491/2000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(832709857281/5000000000000 : ℚ),(1665419714563/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(525437214977/5000000000000 : ℚ),(210174885991/2000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-3177736591307/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (55085018935859/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(40065104680477/5533125000000000 : ℚ), (-32417471323023/278750000000000 : ℚ), (-2390293526460067/4210000000000000 : ℚ)]
          pairSlope := ![(37261769842607/172910156250000 : ℚ), (20513458969809/34843750000000 : ℚ), (2328181458713/1644531250000 : ℚ)]
          pairLower := ![(-17/512 : ℚ), (47/208 : ℚ), (659/1280 : ℚ)]
          pairUpper := ![(257/592 : ℚ), (7/12 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226981185093/2000000000000 : ℚ),(567452962733/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(625966124271/2500000000000 : ℚ),(500772899417/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42875791/500000000000 : ℚ),(857515821/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(805522133163/5000000000000 : ℚ),(1611044266327/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1007932376431/10000000000000 : ℚ),(62995773527/625000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 0 (1/8 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-17050775052117/200000000000000 : ℚ), (-17/10 : ℚ), (-3213616531199/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (82043130636891/200000000000000 : ℚ), (27/10 : ℚ), (79033338837279/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(228331595716293/48256250000000000 : ℚ), (545997156477/93500000000000 : ℚ), (-17931332199962293/95135000000000000 : ℚ)]
          pairSlope := ![(217964361868957/1508007812500000 : ℚ), (2179020579143/5843750000000 : ℚ), (14117427373247/18581054687500 : ℚ)]
          pairLower := ![(-19/592 : ℚ), (-1/64 : ℚ), (105/352 : ℚ)]
          pairUpper := ![(953/2816 : ℚ), (91/160 : ℚ), (3257/5120 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(125373345971/2500000000000 : ℚ),(100298676777/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(472590666351/10000000000000 : ℚ),(29536916647/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47478663563/312500000000 : ℚ),(1519317234017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(731790174419/5000000000000 : ℚ),(1463580348839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(927611479/10000000000000 : ℚ),(23190287/250000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(381545131281/10000000000000 : ℚ),(190772565641/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(53646658413/1000000000000 : ℚ),(536466584131/10000000000000 : ℚ)⟩, ⟨(2179153414617/10000000000000 : ℚ),(1089576707309/5000000000000 : ℚ)⟩, ⟨(589670021647/2000000000000 : ℚ),(737087527059/2500000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-6642385558281/80000000000000 : ℚ), (-7/4 : ℚ), (-6252685778763/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (31622920933351/80000000000000 : ℚ), (11/4 : ℚ), (6085870049193/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1726887726799857/386050000000000000 : ℚ), (1326533621047/233750000000000 : ℚ), (-35557227183438903/190270000000000000 : ℚ)]
          pairSlope := ![(206510470376991/1508007812500000 : ℚ), (2118418485781/5843750000000 : ℚ), (6938972142949/9290527343750 : ℚ)]
          pairLower := ![(-19/592 : ℚ), (-1/64 : ℚ), (105/352 : ℚ)]
          pairUpper := ![(953/2816 : ℚ), (91/160 : ℚ), (3257/5120 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59307013913/1250000000000 : ℚ),(94891222261/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446620412767/10000000000000 : ℚ),(13956887899/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(143740549697/1000000000000 : ℚ),(1437405496971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1383152283907/10000000000000 : ℚ),(345788070977/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(195266489/2500000000000 : ℚ),(781065957/10000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(35915196581/1000000000000 : ℚ),(359151965811/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(508177799069/10000000000000 : ℚ),(50817779907/1000000000000 : ℚ)⟩, ⟨(2118526381713/10000000000000 : ℚ),(1059263190857/5000000000000 : ℚ)⟩, ⟨(1441207281623/5000000000000 : ℚ),(2882414563247/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-5956373238683/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (116558358025077/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2093007850626979/87970000000000000 : ℚ), (-34879831531559/670000000000000 : ℚ), (-151214523977829/535625000000000 : ℚ)]
          pairSlope := ![(49696216015171/171816406250000 : ℚ), (2790292797983/5234375000000 : ℚ), (6271999592727/6695312500000 : ℚ)]
          pairLower := ![(103/1184 : ℚ), (13/128 : ℚ), (267/704 : ℚ)]
          pairUpper := ![(299/704 : ℚ), (5/8 : ℚ), (175/256 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(875937240981/10000000000000 : ℚ),(437968620491/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86339524463/400000000000 : ℚ),(269811013947/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(856033829/625000000000 : ℚ),(2739308253/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(729682996187/10000000000000 : ℚ),(182420749047/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(123815792511/1250000000000 : ℚ),(990526340089/10000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(895147975493/2500000000000 : ℚ),(3580591901973/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-11722417722733/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (45392960526903/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2016348430575277/87970000000000000 : ℚ), (-34210903391351/670000000000000 : ℚ), (-1206927691413861/4285000000000000 : ℚ)]
          pairSlope := ![(11916045005799/42954101562500 : ℚ), (340906233233/654296875000 : ℚ), (30997778961677/33476562500000 : ℚ)]
          pairLower := ![(103/1184 : ℚ), (13/128 : ℚ), (267/704 : ℚ)]
          pairUpper := ![(299/704 : ℚ), (5/8 : ℚ), (175/256 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418657775811/5000000000000 : ℚ),(837315551623/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1031658193793/5000000000000 : ℚ),(2063316387587/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1212230443/1000000000000 : ℚ),(12122304431/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(695154208121/10000000000000 : ℚ),(347577104061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(474505181927/5000000000000 : ℚ),(189802072771/2000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(54892720527/156250000000 : ℚ),(3513134113729/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-51508174233211/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (164568828278727/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-20014333158073/408000000000000 : ℚ), (-10055664501527/110000000000000 : ℚ), (-968794738789441/1830000000000000 : ℚ)]
          pairSlope := ![(14284287901327/31875000000000 : ℚ), (204888734103/343750000000 : ℚ), (19149223434803/14296875000000 : ℚ)]
          pairLower := ![(275/2368 : ℚ), (1/6 : ℚ), (745/1408 : ℚ)]
          pairUpper := ![(35/64 : ℚ), (5/8 : ℚ), (101/128 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60597852039/400000000000 : ℚ),(94684143811/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60951417881/200000000000 : ℚ),(3047570894051/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7469778041/2500000000000 : ℚ),(5975822433/2000000000000 : ℚ)⟩, ⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(1793059777567/10000000000000 : ℚ),(56033118049/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(5274736765713/10000000000000 : ℚ),(2637368382857/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-20480824957009/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (64743872046711/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-97656704461177/2040000000000000 : ℚ), (-224917379907/2500000000000 : ℚ), (-651239717688559/1220000000000000 : ℚ)]
          pairSlope := ![(69378334019347/159375000000000 : ℚ), (729095354307/1250000000000 : ℚ), (12744354358241/9531250000000 : ℚ)]
          pairLower := ![(275/2368 : ℚ), (1/6 : ℚ), (745/1408 : ℚ)]
          pairUpper := ![(35/64 : ℚ), (5/8 : ℚ), (101/128 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(365729017089/2500000000000 : ℚ),(1462916068357/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58858065497/200000000000 : ℚ),(2942903274851/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26829664281/10000000000000 : ℚ),(13414832141/5000000000000 : ℚ)⟩, ⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(1736890538237/10000000000000 : ℚ),(868445269119/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(521262354503/1000000000000 : ℚ),(5212623545031/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-34475318135569/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (127808694076131/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4185903497476533/80690000000000000 : ℚ), (2478784741617/610000000000000 : ℚ), (-3624344145313853/8879375000000000 : ℚ)]
            pairSlope := ![(320099161299687/787988281250000 : ℚ), (1235340888821/4765625000000 : ℚ), (6340046087507/5549609375000 : ℚ)]
            pairLower := ![(725/5184 : ℚ), (-1/64 : ℚ), (667/1408 : ℚ)]
            pairUpper := ![(695/1408 : ℚ), (59/128 : ℚ), (3717/5120 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(506989972581/5000000000000 : ℚ),(1013979945163/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(591706917019/2500000000000 : ℚ),(2366827668077/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(24676703411/5000000000000 : ℚ),(49353406823/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(266037329227/2000000000000 : ℚ),(166273330767/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(29727733573/200000000000 : ℚ),(1486386678651/10000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(210601288841/500000000000 : ℚ),(4212025776821/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-13606628815567/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (49909412161807/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2036747661384721/40345000000000000 : ℚ), (2383455783987/610000000000000 : ℚ), (-58198725320564491/142070000000000000 : ℚ)]
            pairSlope := ![(1238580290726163/3151953125000000 : ℚ), (1188437066037/4765625000000 : ℚ), (31500793901599/27748046875000 : ℚ)]
            pairLower := ![(725/5184 : ℚ), (-1/64 : ℚ), (667/1408 : ℚ)]
            pairUpper := ![(695/1408 : ℚ), (59/128 : ℚ), (3717/5120 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(971902058253/10000000000000 : ℚ),(485951029127/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1134304821859/5000000000000 : ℚ),(2268609643719/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44730194611/10000000000000 : ℚ),(11182548653/2500000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(640705934873/5000000000000 : ℚ),(1281411869747/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(358707882751/2500000000000 : ℚ),(286966306201/2000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(829024081251/2000000000000 : ℚ),(259070025391/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-51873723121573/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (33060645682389/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1359098753293067/11424687500000000 : ℚ), (-251696592153/6250000000000 : ℚ), (-163293459595667/320000000000000 : ℚ)]
            pairSlope := ![(1671876642422547/2856171875000000 : ℚ), (40723090587/97656250000 : ℚ), (8121886558357/6250000000000 : ℚ)]
            pairLower := ![(2479/10368 : ℚ), (13/128 : ℚ), (1505/2816 : ℚ)]
            pairUpper := ![(197/352 : ℚ), (17/32 : ℚ), (195/256 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(381424434717/2500000000000 : ℚ),(1525697738869/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3061170896517/10000000000000 : ℚ),(1530585448259/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20997623933/1000000000000 : ℚ),(209976239331/10000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(460553834171/2500000000000 : ℚ),(368443067337/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2086381000747/10000000000000 : ℚ),(521595250187/2500000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-20628876916043/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (65041313452753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-42789115906211617/365590000000000000 : ℚ), (-21568598949999/550000000000000 : ℚ), (-658036359449527/1280000000000000 : ℚ)]
            pairSlope := ![(1631619634971843/2856171875000000 : ℚ), (434408753507/1074218750000 : ℚ), (32399479985521/25000000000000 : ℚ)]
            pairLower := ![(2479/10368 : ℚ), (13/128 : ℚ), (1505/2816 : ℚ)]
            pairUpper := ![(197/352 : ℚ), (17/32 : ℚ), (195/256 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1473491208287/10000000000000 : ℚ),(46046600259/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2956423338761/10000000000000 : ℚ),(1478211669381/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(195478604579/10000000000000 : ℚ),(9773930229/500000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1785400228477/10000000000000 : ℚ),(892700114239/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(506675384863/2500000000000 : ℚ),(2026701539453/10000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-17050775052117/200000000000000 : ℚ), (-17/10 : ℚ), (-7819157346033/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (82043130636891/200000000000000 : ℚ), (27/10 : ℚ), (50218021352817/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1893637497078247/197210000000000000 : ℚ), (9199621697109/410000000000000 : ℚ), (-211174852770397/1060000000000000 : ℚ)]
          pairSlope := ![(47546420077981/770351562500000 : ℚ), (660614399033/5125000000000 : ℚ), (2583876048347/3312500000000 : ℚ)]
          pairLower := ![(-17/152 : ℚ), (-11/80 : ℚ), (99/320 : ℚ)]
          pairUpper := ![(723/2816 : ℚ), (3/8 : ℚ), (41/64 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(125373345971/2500000000000 : ℚ),(100298676777/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114987608029/5000000000000 : ℚ),(229975216059/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47478663563/312500000000 : ℚ),(1519317234017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185992671677/2000000000000 : ℚ),(464981679193/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2699195867/1000000000000 : ℚ),(26991958671/10000000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(16841085289/400000000000 : ℚ),(210513566113/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(254486791579/10000000000000 : ℚ),(12724339579/500000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-6642385558281/80000000000000 : ℚ), (-7/4 : ℚ), (-3002408847197/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (31622920933351/80000000000000 : ℚ), (11/4 : ℚ), (19078721915473/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(135006276557061/15170000000000000 : ℚ), (173869136669/8200000000000 : ℚ), (-10477085921239/53000000000000 : ℚ)]
          pairSlope := ![(3433537957729/59257812500000 : ℚ), (631194689407/5125000000000 : ℚ), (1270848315287/1656250000000 : ℚ)]
          pairLower := ![(-17/152 : ℚ), (-11/80 : ℚ), (99/320 : ℚ)]
          pairUpper := ![(723/2816 : ℚ), (3/8 : ℚ), (41/64 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59307013913/1250000000000 : ℚ),(94891222261/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107228887399/5000000000000 : ℚ),(214457774799/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(143740549697/1000000000000 : ℚ),(1437405496971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(867214632521/10000000000000 : ℚ),(433607316261/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(604790103/250000000000 : ℚ),(24191604121/10000000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(39704007549/1000000000000 : ℚ),(397040075491/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(237760950773/10000000000000 : ℚ),(118880475387/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-3678308377937/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (86047979761827/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26447257396717/9022000000000000 : ℚ), (27705666391557/17030000000000000 : ℚ), (-140358059527431/477500000000000 : ℚ)]
          pairSlope := ![(63139145238719/352421875000000 : ℚ), (13843303901751/53218750000000 : ℚ), (2854382051411/2984375000000 : ℚ)]
          pairLower := ![(5/304 : ℚ), (-1/160 : ℚ), (249/640 : ℚ)]
          pairUpper := ![(249/704 : ℚ), (21/46 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135231925659/2500000000000 : ℚ),(540927702637/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15934811067/100000000000 : ℚ),(1593481106701/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(699449/625000000000 : ℚ),(2238237/2000000000000 : ℚ)⟩, ⟨(24428810977/312500000000 : ℚ),(156344390253/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(302177456843/5000000000000 : ℚ),(604354913687/10000000000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-7174751678833/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (6642616964841/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-125637417042367/45110000000000000 : ℚ), (5327393260123/3406000000000000 : ℚ), (-560485826245829/1910000000000000 : ℚ)]
          pairSlope := ![(59943987526841/352421875000000 : ℚ), (266221791431/1064375000000 : ℚ), (2822935591973/2984375000000 : ℚ)]
          pairLower := ![(5/304 : ℚ), (-1/160 : ℚ), (249/640 : ℚ)]
          pairUpper := ![(249/704 : ℚ), (21/46 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128120565693/2500000000000 : ℚ),(512482262773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1509685673827/10000000000000 : ℚ),(377421418457/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(2170751/2500000000000 : ℚ),(1736601/2000000000000 : ℚ)⟩, ⟨(745681341127/10000000000000 : ℚ),(93210167641/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(14343772899/250000000000 : ℚ),(573750915961/10000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-21127284297991/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (93898890380763/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10233237952027/2898000000000000 : ℚ), (9199621697109/410000000000000 : ℚ), (-952988279936117/2138000000000000 : ℚ)]
          pairSlope := ![(24408948122603/113203125000000 : ℚ), (660614399033/5125000000000 : ℚ), (1013819370957/835156250000 : ℚ)]
          pairLower := ![(5/304 : ℚ), (-11/80 : ℚ), (617/1280 : ℚ)]
          pairUpper := ![(557/1408 : ℚ), (3/8 : ℚ), (73/96 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124278142929/2000000000000 : ℚ),(310695357323/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54339635637/312500000000 : ℚ),(347773668077/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(348532301011/2500000000000 : ℚ),(278825840809/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(817677145173/10000000000000 : ℚ),(408838572587/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(2386763553617/5000000000000 : ℚ),(954705421447/2000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-8263189222887/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (36336599664431/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-342161762553071/101430000000000000 : ℚ), (173869136669/8200000000000 : ℚ), (-2395311181206819/5345000000000000 : ℚ)]
          pairSlope := ![(163125421336163/792421875000000 : ℚ), (631194689407/5125000000000 : ℚ), (10093271716887/8351562500000 : ℚ)]
          pairLower := ![(5/304 : ℚ), (-11/80 : ℚ), (617/1280 : ℚ)]
          pairUpper := ![(557/1408 : ℚ), (3/8 : ℚ), (73/96 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(590227801633/10000000000000 : ℚ),(295113900817/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165166362111/1000000000000 : ℚ),(1651663621111/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(336044501147/2500000000000 : ℚ),(1344178004589/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(780628649369/10000000000000 : ℚ),(78062864937/1000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(4708601910217/10000000000000 : ℚ),(2354300955109/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-36158736500231/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (131703360409179/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1032229606213559/23040000000000000 : ℚ), (27705666391557/17030000000000000 : ℚ), (-276916011390439/505000000000000 : ℚ)]
          pairSlope := ![(54135827996767/144000000000000 : ℚ), (13843303901751/53218750000000 : ℚ), (1278915265857/937011718750 : ℚ)]
          pairLower := ![(79/608 : ℚ), (-1/160 : ℚ), (1387/2560 : ℚ)]
          pairUpper := ![(167/352 : ℚ), (21/46 : ℚ), (19/24 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212698450001/2000000000000 : ℚ),(531746125003/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76217222459/312500000000 : ℚ),(2438951118689/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40462571743/10000000000000 : ℚ),(1264455367/312500000000 : ℚ)⟩, ⟨(699449/625000000000 : ℚ),(2238237/2000000000000 : ℚ)⟩, ⟨(1911430618609/10000000000000 : ℚ),(191143061861/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(667789037029/5000000000000 : ℚ),(1335578074059/10000000000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-14283641016257/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (51475709200861/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-334070105451439/7680000000000000 : ℚ), (5327393260123/3406000000000000 : ℚ), (-279378164368737/505000000000000 : ℚ)]
          pairSlope := ![(27870332039/76800000000 : ℚ), (266221791431/1064375000000 : ℚ), (2554742238189/1874023437500 : ℚ)]
          pairLower := ![(79/608 : ℚ), (-1/160 : ℚ), (1387/2560 : ℚ)]
          pairUpper := ![(167/352 : ℚ), (21/46 : ℚ), (19/24 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255065018147/2500000000000 : ℚ),(1020260072589/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93592198547/400000000000 : ℚ),(584951240919/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36537569801/10000000000000 : ℚ),(18268784901/5000000000000 : ℚ)⟩, ⟨(2170751/2500000000000 : ℚ),(1736601/2000000000000 : ℚ)⟩, ⟨(1853746582313/10000000000000 : ℚ),(926873291157/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(643350992713/5000000000000 : ℚ),(1286701985427/10000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (1/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-64982315727983/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (190497459008223/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(0 : ℚ), (-989200097803429/13430000000000000 : ℚ), (-355668854752373/421250000000000 : ℚ)]
          pairSlope := ![(6266294340297/16796875000000 : ℚ), (250150977737941/419687500000000 : ℚ), (5835984350163/3291015625000 : ℚ)]
          pairLower := ![(0 : ℚ), (3/23 : ℚ), (29/44 : ℚ)]
          pairUpper := ![(215/384 : ℚ), (73/112 : ℚ), (115/128 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1911244580233/10000000000000 : ℚ),(955622290117/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1763865361187/5000000000000 : ℚ),(28221845779/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(2044241661/500000000000 : ℚ),(40884833221/10000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1044382390049/5000000000000 : ℚ),(2088764780099/10000000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-5189975888361/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (75267787496781/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(0 : ℚ), (-19468951950097/268600000000000 : ℚ), (-578580696198613/674000000000000 : ℚ)]
          pairSlope := ![(70781164143/195312500000 : ℚ), (490206270850919/839375000000000 : ℚ), (23492086493469/13164062500000 : ℚ)]
          pairLower := ![(0 : ℚ), (3/23 : ℚ), (29/44 : ℚ)]
          pairUpper := ![(215/384 : ℚ), (73/112 : ℚ), (115/128 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185356281727/1000000000000 : ℚ),(1853562817271/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(684252613607/2000000000000 : ℚ),(855315767009/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(36925969057/10000000000000 : ℚ),(18462984529/5000000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(405812007753/2000000000000 : ℚ),(1014530019383/5000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-107995524691299/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (262296286275123/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3480420590743/30000000000000 : ℚ), (-989200097803429/13430000000000000 : ℚ), (-12417881113069/9375000000000 : ℚ)]
          pairSlope := ![(464770800569/625000000000 : ℚ), (250150977737941/419687500000000 : ℚ), (21792881113069/9375000000000 : ℚ)]
          pairLower := ![(1/6 : ℚ), (3/23 : ℚ), (73/88 : ℚ)]
          pairUpper := ![(35/48 : ℚ), (73/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3176338961507/10000000000000 : ℚ),(794084740377/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1214334658681/2500000000000 : ℚ),(194293545389/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(2044241661/500000000000 : ℚ),(40884833221/10000000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-43534273408049/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (104615849430191/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-323200104227/2812500000000 : ℚ), (-19468951950097/268600000000000 : ℚ), (-4242239651211/3125000000000 : ℚ)]
          pairSlope := ![(1374315238787/1875000000000 : ℚ), (490206270850919/839375000000000 : ℚ), (7367239651211/3125000000000 : ℚ)]
          pairLower := ![(1/6 : ℚ), (3/23 : ℚ), (73/88 : ℚ)]
          pairUpper := ![(35/48 : ℚ), (73/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(777397739429/2500000000000 : ℚ),(3109590957717/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475526588319/1000000000000 : ℚ),(4755265883191/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(36925969057/10000000000000 : ℚ),(18462984529/5000000000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-137189288847357/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (304943763465387/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-979764029880709/4715000000000000 : ℚ), (-5950327661233031/13970000000000000 : ℚ), (-31173182661047/26406250000000 : ℚ)]
            pairSlope := ![(66782604910887/73671875000000 : ℚ), (1021867481070681/873125000000000 : ℚ), (57579432661047/26406250000000 : ℚ)]
            pairLower := ![(239/928 : ℚ), (49/101 : ℚ), (535/704 : ℚ)]
            pairUpper := ![(49/64 : ℚ), (41/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126093096367/312500000000 : ℚ),(806995816749/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141177668271/250000000000 : ℚ),(5647106730841/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(256622538549/10000000000000 : ℚ),(5132450771/200000000000 : ℚ)⟩, ⟨(354651430177/2500000000000 : ℚ),(1418605720709/10000000000000 : ℚ)⟩, ⟨(2382753060861/5000000000000 : ℚ),(4765506121723/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-55548212478861/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (122165743214009/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-195261328704567/943000000000000 : ℚ), (-5976074543537023/13970000000000000 : ℚ), (-31887770093837/26406250000000 : ℚ)]
            pairSlope := ![(132182879608483/147343750000000 : ℚ), (2032232263809769/1746250000000000 : ℚ), (58294020093837/26406250000000 : ℚ)]
            pairLower := ![(239/928 : ℚ), (49/101 : ℚ), (535/704 : ℚ)]
            pairUpper := ![(49/64 : ℚ), (41/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1983864731387/5000000000000 : ℚ),(158709178511/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5552988327909/10000000000000 : ℚ),(555298832791/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(239793437251/10000000000000 : ℚ),(59948359313/2500000000000 : ℚ)⟩, ⟨(342054612281/2500000000000 : ℚ),(10945747593/80000000000 : ℚ)⟩, ⟨(587567953479/1250000000000 : ℚ),(4700543627833/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-111208296973069/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (267182634637683/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-40966297748541/332187500000000 : ℚ), (-28080366519239/103125000000000 : ℚ), (-792216950851/670312500000 : ℚ)]
            pairSlope := ![(475567456251897/664375000000000 : ℚ), (744906065291747/825000000000000 : ℚ), (1462529450851/670312500000 : ℚ)]
            pairLower := ![(3/16 : ℚ), (41/106 : ℚ), (1363/1792 : ℚ)]
            pairUpper := ![(91/131 : ℚ), (19/29 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(408854032989/1250000000000 : ℚ),(3270832263913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1236956641841/2500000000000 : ℚ),(989565313473/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(384734011929/5000000000000 : ℚ),(769468023859/10000000000000 : ℚ)⟩, ⟨(2388340266337/5000000000000 : ℚ),(191067221307/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(3739204872719/10000000000000 : ℚ),(46740060909/125000000000 : ℚ)⟩, ⟨(3192714820513/10000000000000 : ℚ),(1596357410257/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-44853723234919/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (106622617345519/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1297127180540593/10630000000000000 : ℚ), (-1119445562290501/4125000000000000 : ℚ), (-8103918811/6703125000 : ℚ)]
            pairSlope := ![(18714823606031/26575000000000 : ℚ), (1838361672264583/2062500000000000 : ℚ), (14807043811/6703125000 : ℚ)]
            pairLower := ![(3/16 : ℚ), (41/106 : ℚ), (1363/1792 : ℚ)]
            pairUpper := ![(91/131 : ℚ), (19/29 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3203837373921/10000000000000 : ℚ),(1601918686961/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2423241303307/5000000000000 : ℚ),(969296521323/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(733777644891/10000000000000 : ℚ),(183444411223/2500000000000 : ℚ)⟩, ⟨(4711770067499/10000000000000 : ℚ),(1884708027/4000000000 : ℚ)⟩]
            upperPowers := ![⟨(458963109061/1250000000000 : ℚ),(3671704872489/10000000000000 : ℚ)⟩, ⟨(3125920354409/10000000000000 : ℚ),(312592035441/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-3847496984983/8000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (243853877480193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1616559429375929/11102000000000000 : ℚ), (-37539968044903/181250000000000 : ℚ), (-10090246034277673/10430000000000000 : ℚ)]
            pairSlope := ![(155128409245977/216835937500000 : ℚ), (18808064198801/22656250000000 : ℚ), (19497323835957/10185546875000 : ℚ)]
            pairLower := ![(493/2144 : ℚ), (27/92 : ℚ), (509/704 : ℚ)]
            pairUpper := ![(127/192 : ℚ), (11/16 : ℚ), (465/512 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2829041900721/10000000000000 : ℚ),(1414520950361/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4515812545929/10000000000000 : ℚ),(451581254593/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47241076117/2500000000000 : ℚ),(188964304469/10000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(1041434213871/2500000000000 : ℚ),(833147371097/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(409512103347/1250000000000 : ℚ),(3276096826777/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-38691234718021/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (97051837041511/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1142646539331183/7930000000000000 : ℚ), (-149261859894103/725000000000000 : ℚ), (-5141099417571403/5215000000000000 : ℚ)]
            pairSlope := ![(43552614028383/61953125000000 : ℚ), (74179379553441/90625000000000 : ℚ), (2457774012584/1273193359375 : ℚ)]
            pairLower := ![(493/2144 : ℚ), (27/92 : ℚ), (509/704 : ℚ)]
            pairUpper := ![(127/192 : ℚ), (11/16 : ℚ), (465/512 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1381829811357/5000000000000 : ℚ),(552731924543/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17645788553/40000000000 : ℚ),(4411447138251/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43893568391/2500000000000 : ℚ),(35114854713/2000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(4098727907373/10000000000000 : ℚ),(2049363953687/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1604544839263/5000000000000 : ℚ),(3209089678527/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-28236850507357/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (310505110766793/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9210820201759603/26965000000000000 : ℚ), (-37539968044903/181250000000000 : ℚ), (-282859187843/203125000000 : ℚ)]
            pairSlope := ![(465024596773629/421328125000000 : ℚ), (18808064198801/22656250000000 : ℚ), (485984187843/203125000000 : ℚ)]
            pairLower := ![(1597/4288 : ℚ), (27/92 : ℚ), (1213/1408 : ℚ)]
            pairUpper := ![(19/24 : ℚ), (11/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2076239007893/5000000000000 : ℚ),(4152478015787/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5750094643829/10000000000000 : ℚ),(575009464383/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(694760911903/10000000000000 : ℚ),(21711278497/312500000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(1671617861631/2500000000000 : ℚ),(267458857861/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-57196176147667/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (124459855175689/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9233239537694433/26965000000000000 : ℚ), (-149261859894103/725000000000000 : ℚ), (-5440157026397/3808593750000 : ℚ)]
            pairSlope := ![(924355939102881/842656250000000 : ℚ), (74179379553441/90625000000000 : ℚ), (9248750776397/3808593750000 : ℚ)]
            pairLower := ![(1597/4288 : ℚ), (27/92 : ℚ), (1213/1408 : ℚ)]
            pairUpper := ![(19/24 : ℚ), (11/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4085441153403/10000000000000 : ℚ),(1021360288351/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5657266144349/10000000000000 : ℚ),(113145322887/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165320949971/2500000000000 : ℚ),(132256759977/2000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(6636817899491/10000000000000 : ℚ),(1659204474873/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-51647630007253/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (164849226688827/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(268326282730189/9810000000000000 : ℚ), (-3631747278439/643750000000000 : ℚ), (-370550517731/375000000000 : ℚ)]
          pairSlope := ![(797865199419643/2452500000000000 : ℚ), (89408685915843/321875000000000 : ℚ), (745550517731/375000000000 : ℚ)]
          pairLower := ![(-5/62 : ℚ), (1/49 : ℚ), (53/80 : ℚ)]
          pairUpper := ![(83/148 : ℚ), (11/24 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(379761985347/2500000000000 : ℚ),(1519047941389/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7631908643/25000000000 : ℚ),(3052763457201/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5581249719/5000000000000 : ℚ),(11162499439/10000000000000 : ℚ)⟩, ⟨(273193639/10000000000000 : ℚ),(6829841/250000000000 : ℚ)⟩, ⟨(164502267021/500000000000 : ℚ),(3290045340421/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-4107460806979/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (64857432375659/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(389727408672503/14715000000000000 : ℚ), (-27962867530803/5150000000000000 : ℚ), (-377999281243/375000000000 : ℚ)]
          pairSlope := ![(2326516966827397/7357500000000000 : ℚ), (85990967862177/321875000000000 : ℚ), (752999281243/375000000000 : ℚ)]
          pairLower := ![(-5/62 : ℚ), (1/49 : ℚ), (53/80 : ℚ)]
          pairUpper := ![(83/148 : ℚ), (11/24 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293390057641/2000000000000 : ℚ),(733475144103/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184254069249/625000000000 : ℚ),(589613021597/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9842158751/10000000000000 : ℚ),(307567461/312500000000 : ℚ)⟩, ⟨(4497703/200000000000 : ℚ),(224885151/10000000000000 : ℚ)⟩, ⟨(805751617203/2500000000000 : ℚ),(3223006468813/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-34987997765499/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (129002115329181/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(39571095874933/1018000000000000 : ℚ), (1423638228491/112812500000000 : ℚ), (-843133948311/850000000000 : ℚ)]
          pairSlope := ![(1311748627803/6362500000000 : ℚ), (273061306618529/1805000000000000 : ℚ), (1693133948311/850000000000 : ℚ)]
          pairLower := ![(-5/32 : ℚ), (-1/13 : ℚ), (101/152 : ℚ)]
          pairUpper := ![(12/25 : ℚ), (23/62 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1029058757807/10000000000000 : ℚ),(64316172363/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2388928061651/10000000000000 : ℚ),(597232015413/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(207286032489/625000000000 : ℚ),(132663060793/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(344581017903/2500000000000 : ℚ),(1378324071613/10000000000000 : ℚ)⟩, ⟨(21481154429/312500000000 : ℚ),(687396941729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-13812747211281/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (50389216759299/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4734531801929/127250000000000 : ℚ), (21570615112439/1805000000000000 : ℚ), (-21503291307433/21250000000000 : ℚ)]
          pairSlope := ![(126798425807/636250000000 : ℚ), (52027520943541/361000000000000 : ℚ), (42753291307433/21250000000000 : ℚ)]
          pairLower := ![(-5/32 : ℚ), (-1/13 : ℚ), (101/152 : ℚ)]
          pairUpper := ![(12/25 : ℚ), (23/62 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(246656200201/2500000000000 : ℚ),(197324960161/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(572604735901/2500000000000 : ℚ),(458083788721/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(1624740159939/5000000000000 : ℚ),(3249480319879/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1328658599559/10000000000000 : ℚ),(33216464989/250000000000 : ℚ)⟩, ⟨(327072783731/5000000000000 : ℚ),(654145567463/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-88564812249801/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (231501057373323/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5388092941062641/83892500000000000 : ℚ), (-210069066812499/1270000000000000 : ℚ), (-2824289826491/2386718750000 : ℚ)]
            pairSlope := ![(5814972819752193/10486562500000000 : ℚ), (6782161828221/9921875000000 : ℚ), (5211008576491/2386718750000 : ℚ)]
            pairLower := ![(121/992 : ℚ), (11/37 : ℚ), (1949/2560 : ℚ)]
            pairUpper := ![(42/67 : ℚ), (7/12 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260484741911/1000000000000 : ℚ),(2604847419111/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(535882077253/1250000000000 : ℚ),(171482264721/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17057249003/5000000000000 : ℚ),(34114498007/10000000000000 : ℚ)⟩, ⟨(189053881897/5000000000000 : ℚ),(75621552759/2000000000000 : ℚ)⟩, ⟨(1197247855877/2500000000000 : ℚ),(4788991423509/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-7114124710677/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (91994752109491/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10582024522142399/167785000000000000 : ℚ), (-20764242536253/127000000000000 : ℚ), (-2889142408407/2386718750000 : ℚ)]
            pairSlope := ![(5686199364594987/10486562500000000 : ℚ), (106306140410481/158750000000000 : ℚ), (5275861158407/2386718750000 : ℚ)]
            pairLower := ![(121/992 : ℚ), (11/37 : ℚ), (1949/2560 : ℚ)]
            pairUpper := ![(42/67 : ℚ), (7/12 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63518970631/250000000000 : ℚ),(2540758825241/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209078982067/500000000000 : ℚ),(4181579641341/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15354040233/5000000000000 : ℚ),(30708080467/10000000000000 : ℚ)⟩, ⟨(355856696681/10000000000000 : ℚ),(177928348341/5000000000000 : ℚ)⟩, ⟨(590517355199/1250000000000 : ℚ),(4724138841593/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-2762698846651/8000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (197952392053593/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4380106046320333/175885000000000000 : ℚ), (-125623799504501/1351250000000000 : ℚ), (-26777440275941/22597656250000 : ℚ)]
            pairSlope := ![(36053657661567/85881347656250 : ℚ), (1364711921414303/2702500000000000 : ℚ), (49375096525941/22597656250000 : ℚ)]
            pairLower := ![(31/512 : ℚ), (25/116 : ℚ), (3707/4864 : ℚ)]
            pairUpper := ![(77/137 : ℚ), (16/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2031396210771/10000000000000 : ℚ),(507849052693/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3665785038029/10000000000000 : ℚ),(366578503803/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5148108349/10000000000000 : ℚ),(102962167/200000000000 : ℚ)⟩, ⟨(79317945553/5000000000000 : ℚ),(158635891107/10000000000000 : ℚ)⟩, ⟨(4802621418321/10000000000000 : ℚ),(2401310709161/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2110471183477/10000000000000 : ℚ),(1055235591739/5000000000000 : ℚ)⟩, ⟨(1676669174103/10000000000000 : ℚ),(209583646763/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-27612393630497/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (78301675881759/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-426611565359203/17588500000000000 : ℚ), (-984469551296931/10810000000000000 : ℚ), (-10957169787301/9039062500000 : ℚ)]
            pairSlope := ![(280310761406053/687050781250000 : ℚ), (13262142063269/27025000000000 : ℚ), (19996232287301/9039062500000 : ℚ)]
            pairLower := ![(31/512 : ℚ), (25/116 : ℚ), (3707/4864 : ℚ)]
            pairUpper := ![(77/137 : ℚ), (16/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(493078457687/2500000000000 : ℚ),(1972313830749/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1779583542767/5000000000000 : ℚ),(711833417107/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2237289939/5000000000000 : ℚ),(4474579879/10000000000000 : ℚ)⟩, ⟨(18364773081/1250000000000 : ℚ),(146918184649/10000000000000 : ℚ)⟩, ⟨(1184458402151/2500000000000 : ℚ),(947566721721/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2050538531747/10000000000000 : ℚ),(512634632937/2500000000000 : ℚ)⟩, ⟨(405532161937/2500000000000 : ℚ),(1622128647749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-60090581282167/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (181338009769647/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-388141502714819/8720000000000000 : ℚ), (-1921605584369/38000000000000 : ℚ), (-6842058272507799/7030000000000000 : ℚ)]
            pairSlope := ![(24037321133891/54500000000000 : ℚ), (10300513345253/23750000000000 : ℚ), (1318751614461/686523437500 : ℚ)]
            pairLower := ![(17/160 : ℚ), (1/8 : ℚ), (929/1280 : ℚ)]
            pairUpper := ![(649/1184 : ℚ), (28/53 : ℚ), (349/384 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1767370037709/10000000000000 : ℚ),(176737003771/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335811129203/1000000000000 : ℚ),(3358111292031/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23501096973/10000000000000 : ℚ),(11750548487/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(84179337871/200000000000 : ℚ),(4208966893551/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(986236540401/5000000000000 : ℚ),(1972473080803/10000000000000 : ℚ)⟩, ⟨(44639759421/250000000000 : ℚ),(1785590376841/10000000000000 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-23961673374853/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (71545016154777/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-567885089681123/13080000000000000 : ℚ), (-84306791562949/1710000000000000 : ℚ), (-1743235028254851/1757500000000000 : ℚ)]
            pairSlope := ![(35021459475823/81750000000000 : ℚ), (4496185841837/10687500000000 : ℚ), (2128052604147/1098437500000 : ℚ)]
            pairLower := ![(17/160 : ℚ), (1/8 : ℚ), (929/1280 : ℚ)]
            pairUpper := ![(649/1184 : ℚ), (28/53 : ℚ), (349/384 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855774049101/5000000000000 : ℚ),(1711548098203/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3252046188853/10000000000000 : ℚ),(1626023094427/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(525224033/250000000000 : ℚ),(21008961321/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1035513596459/2500000000000 : ℚ),(4142054385837/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(957030412439/5000000000000 : ℚ),(1914060824879/10000000000000 : ℚ)⟩, ⟨(4323803547/25000000000 : ℚ),(1729521418801/10000000000000 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-90343849856257/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (46883640750759/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3222279935289/22304687500000 : ℚ), (-1921605584369/38000000000000 : ℚ), (-382674529537/274218750000 : ℚ)]
            pairSlope := ![(199168052173/278808593750 : ℚ), (10300513345253/23750000000000 : ℚ), (656893279537/274218750000 : ℚ)]
            pairLower := ![(73/320 : ℚ), (1/8 : ℚ), (2209/2560 : ℚ)]
            pairUpper := ![(49/74 : ℚ), (28/53 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1328586027297/5000000000000 : ℚ),(531434410919/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1085269461823/2500000000000 : ℚ),(4341077847293/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(184955300031/10000000000000 : ℚ),(2889926563/156250000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3357766801157/5000000000000 : ℚ),(1343106720463/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(44639759421/250000000000 : ℚ),(1785590376841/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-36298511577031/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (93188293733249/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7346374056393743/51390000000000000 : ℚ), (-84306791562949/1710000000000000 : ℚ), (-1962706637231/1371093750000 : ℚ)]
            pairSlope := ![(7045511320079/10037109375000 : ℚ), (4496185841837/10687500000000 : ℚ), (3333800387231/1371093750000 : ℚ)]
            pairLower := ![(73/320 : ℚ), (1/8 : ℚ), (2209/2560 : ℚ)]
            pairUpper := ![(49/74 : ℚ), (28/53 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2592750826929/10000000000000 : ℚ),(259275082693/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4235831533329/10000000000000 : ℚ),(423583153333/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17178111801/1000000000000 : ℚ),(171781118011/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(208318737899/312500000000 : ℚ),(6666199612769/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(4323803547/25000000000 : ℚ),(1729521418801/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (1/8 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 2 (-5/8 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-5/8 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-58502405739383/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (178305428384163/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4953233605953659/55471250000000000 : ℚ), (146603182208919/3670000000000000 : ℚ), (-7621692851398441/11590000000000000 : ℚ)]
          pairSlope := ![(1980532387782223/3466953125000000 : ℚ), (11149324575291/45875000000000 : ℚ), (174290273952949/113183593750000 : ℚ)]
          pairLower := ![(25/146 : ℚ), (-1/7 : ℚ), (25/44 : ℚ)]
          pairUpper := ![(849/1408 : ℚ), (41/80 : ℚ), (1545/1792 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1720658992333/10000000000000 : ℚ),(860329496167/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825488094371/2500000000000 : ℚ),(660390475497/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(85248218663/10000000000000 : ℚ),(10656027333/1250000000000 : ℚ)⟩, ⟨(6533491117/1250000000000 : ℚ),(52267928937/10000000000000 : ℚ)⟩, ⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(637916160451/2500000000000 : ℚ),(510332928361/2000000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(3350150335457/5000000000000 : ℚ),(1340060134183/2000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-23316805195373/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (2812546281479/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7790084902930997/88754000000000000 : ℚ), (140886602480871/3670000000000000 : ℚ), (-1543336733861477/2318000000000000 : ℚ)]
          pairSlope := ![(77405520203517/138678125000000 : ℚ), (5402368452733/22937500000000 : ℚ), (174716370692171/113183593750000 : ℚ)]
          pairLower := ![(25/146 : ℚ), (-1/7 : ℚ), (25/44 : ℚ)]
          pairUpper := ![(849/1408 : ℚ), (41/80 : ℚ), (1545/1792 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(832743042691/5000000000000 : ℚ),(1665486085383/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1598037659931/5000000000000 : ℚ),(3196075319863/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39024259847/5000000000000 : ℚ),(15609703939/2000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2487933955669/10000000000000 : ℚ),(248793395567/1000000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(665079889099/1000000000000 : ℚ),(6650798890991/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-41898064107059/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (144504378729837/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4388540947978433/115590000000000000 : ℚ), (51205183323439/1110000000000000 : ℚ), (-6928124212514081/10446000000000000 : ℚ)]
          pairSlope := ![(757680781590337/1806093750000000 : ℚ), (24916974122941/277500000000000 : ℚ), (631198307537/408046875000 : ℚ)]
          pairLower := ![(7/74 : ℚ), (-1/4 : ℚ), (4/7 : ℚ)]
          pairUpper := ![(379/704 : ℚ), (17/43 : ℚ), (2209/2560 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1232296003147/10000000000000 : ℚ),(308074000787/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(535201402703/2000000000000 : ℚ),(669001753379/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2146589881/1250000000000 : ℚ),(17172719049/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1878796261039/10000000000000 : ℚ),(23484953263/125000000000 : ℚ)⟩, ⟨(204073807001/2500000000000 : ℚ),(163259045601/2000000000000 : ℚ)⟩, ⟨(3357766801157/5000000000000 : ℚ),(1343106720463/2000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-132768317643/640000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (56633228180947/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-356182194558417/9632500000000000 : ℚ), (4853527133077/111000000000000 : ℚ), (-17538545171516521/26115000000000000 : ℚ)]
          pairSlope := ![(122524186705239/301015625000000 : ℚ), (24007504858339/277500000000000 : ℚ), (31640856007481/20402343750000 : ℚ)]
          pairLower := ![(7/74 : ℚ), (-1/4 : ℚ), (4/7 : ℚ)]
          pairUpper := ![(379/704 : ℚ), (17/43 : ℚ), (2209/2560 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47417256301/400000000000 : ℚ),(592715703763/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(643559411147/2500000000000 : ℚ),(2574237644589/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3052547119/2000000000000 : ℚ),(3815683899/2500000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1821516102257/10000000000000 : ℚ),(910758051129/5000000000000 : ℚ)⟩, ⟨(779284935593/10000000000000 : ℚ),(389642467797/5000000000000 : ℚ)⟩, ⟨(208318737899/312500000000 : ℚ),(6666199612769/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-20481314407057/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (253665610102989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-63143701745243/283700000000000 : ℚ), (5296453364523/671600000000000 : ℚ), (-27134920681559/21250000000000 : ℚ)]
          pairSlope := ![(81229106619593/88656250000000 : ℚ), (513091054827/1679000000000 : ℚ), (48384920681559/21250000000000 : ℚ)]
          pairLower := ![(41/148 : ℚ), (-1/39 : ℚ), (71/88 : ℚ)]
          pairUpper := ![(121/160 : ℚ), (41/80 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752989500259/2500000000000 : ℚ),(3011958001037/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4697511298203/10000000000000 : ℚ),(1174377824551/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(312471046259/10000000000000 : ℚ),(15623552313/500000000000 : ℚ)⟩, ⟨(126492731/2500000000000 : ℚ),(20238837/400000000000 : ℚ)⟩, ⟨(560137084713/1000000000000 : ℚ),(5601370847131/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-41240697450747/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (20214805344877/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6294336526146147/28370000000000000 : ℚ), (25590020219407/3358000000000000 : ℚ), (-27792689711499/21250000000000 : ℚ)]
          pairSlope := ![(160762928950641/177312500000000 : ℚ), (31015425078027/104937500000000 : ℚ), (49042689711499/21250000000000 : ℚ)]
          pairLower := ![(41/148 : ℚ), (-1/39 : ℚ), (71/88 : ℚ)]
          pairUpper := ![(121/160 : ℚ), (41/80 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2945764103623/10000000000000 : ℚ),(368220512953/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4594273942017/10000000000000 : ℚ),(2297136971009/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18315378833/625000000000 : ℚ),(293046061329/10000000000000 : ℚ)⟩, ⟨(105320361/2500000000000 : ℚ),(84256289/2000000000000 : ℚ)⟩, ⟨(554157366259/1000000000000 : ℚ),(5541573662591/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-113838005327887/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (271143391376277/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5584011669096817/15230000000000000 : ℚ), (59721442271943/2390000000000000 : ℚ), (-29209671847489/23750000000000 : ℚ)]
            pairSlope := ![(1070126435598671/951875000000000 : ℚ), (41325731349/298750000000 : ℚ), (52959671847489/23750000000000 : ℚ)]
            pairLower := ![(37/92 : ℚ), (-1/7 : ℚ), (69/88 : ℚ)]
            pairUpper := ![(137/176 : ℚ), (25/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3348176627289/10000000000000 : ℚ),(334817662729/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8033878263/16000000000 : ℚ),(627646739297/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(53431521167/625000000000 : ℚ),(854904338673/10000000000000 : ℚ)⟩, ⟨(6533491117/1250000000000 : ℚ),(52267928937/10000000000000 : ℚ)⟩, ⟨(2074193751/4000000000 : ℚ),(5185484377501/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-1837369666357/3200000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (866000387967/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-280045543741109/761500000000000 : ℚ), (56551387782343/2390000000000000 : ℚ), (-29899167527747/23750000000000 : ℚ)]
            pairSlope := ![(1063744046051203/951875000000000 : ℚ), (4945665824883/37343750000000 : ℚ), (53649167527747/23750000000000 : ℚ)]
            pairLower := ![(37/92 : ℚ), (-1/7 : ℚ), (69/88 : ℚ)]
            pairUpper := ![(137/176 : ℚ), (25/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65620345227/200000000000 : ℚ),(3281017261351/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1230114187453/2500000000000 : ℚ),(4920456749813/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6534738347/80000000000 : ℚ),(6381580417/78125000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(2561401476011/5000000000000 : ℚ),(5122802952023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-17009785469367/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (225671286265659/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1631806253252529/6890000000000000 : ℚ), (2728988611141/105000000000000 : ℚ), (-18498341838311/15000000000000 : ℚ)]
            pairSlope := ![(1528767654878871/1722500000000000 : ℚ), (121133059601/13125000000000 : ℚ), (33498341838311/15000000000000 : ℚ)]
            pairLower := ![(103/324 : ℚ), (-1/4 : ℚ), (11/14 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (19/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2501439039611/10000000000000 : ℚ),(625359759903/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261193618363/625000000000 : ℚ),(4179097893809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90618939379/2000000000000 : ℚ),(7079604639/156250000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3884671924457/10000000000000 : ℚ),(1942335962229/5000000000000 : ℚ)⟩, ⟨(56920299517/2000000000000 : ℚ),(142300748793/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-34132910986521/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (89610849463509/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3250575055042067/13780000000000000 : ℚ), (17855785677887/735000000000000 : ℚ), (-18935839588931/15000000000000 : ℚ)]
            pairSlope := ![(3019938506847603/3445000000000000 : ℚ), (3228853594987/367500000000000 : ℚ), (33935839588931/15000000000000 : ℚ)]
            pairLower := ![(103/324 : ℚ), (-1/4 : ℚ), (11/14 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (19/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19047383363/78125000000 : ℚ),(487613014093/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4073220430159/10000000000000 : ℚ),(50915255377/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13370683589/312500000000 : ℚ),(427861874849/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3817242915081/10000000000000 : ℚ),(1908621457541/5000000000000 : ℚ)⟩, ⟨(266447680317/10000000000000 : ℚ),(133223840159/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-17607087818263/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (230628848268969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3527648643028121/19670000000000000 : ℚ), (-10055664501527/110000000000000 : ℚ), (-103819355261951/117400000000000 : ℚ)]
          pairSlope := ![(30064759203313/38417968750000 : ℚ), (204888734103/343750000000 : ℚ), (10409966967653/5732421875000 : ℚ)]
          pairLower := ![(313/1184 : ℚ), (1/6 : ℚ), (483/704 : ℚ)]
          pairUpper := ![(87/128 : ℚ), (5/8 : ℚ), (229/256 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2589277620331/10000000000000 : ℚ),(647319405083/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4270904597573/10000000000000 : ℚ),(2135452298787/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(34421526639/1250000000000 : ℚ),(275372213113/10000000000000 : ℚ)⟩, ⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(3615855557061/10000000000000 : ℚ),(1807927778531/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(881404112827/2500000000000 : ℚ),(3525616451309/10000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(7401298090753/10000000000000 : ℚ),(3700649045377/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-35354084100591/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (91637976033329/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-54692125286111/307343750000000 : ℚ), (-224917379907/2500000000000 : ℚ), (-2640740119879393/2935000000000000 : ℚ)]
          pairSlope := ![(59210241514419/76835937500000 : ℚ), (729095354307/1250000000000 : ℚ), (4192968690933/2292968750000 : ℚ)]
          pairLower := ![(313/1184 : ℚ), (1/6 : ℚ), (483/704 : ℚ)]
          pairUpper := ![(87/128 : ℚ), (5/8 : ℚ), (229/256 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2525291721469/10000000000000 : ℚ),(252529172147/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4165362546969/10000000000000 : ℚ),(416536254697/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(257649762631/10000000000000 : ℚ),(32206220329/1250000000000 : ℚ)⟩, ⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(3548377338001/10000000000000 : ℚ),(1774188669001/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(691640671601/2000000000000 : ℚ),(1729101679003/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(7360167057031/10000000000000 : ℚ),(920020882129/1250000000000 : ℚ)⟩] }
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-89407077514933/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (46576965278349/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-51076566251897659/194435000000000000 : ℚ), (-28044748428217/1030000000000000 : ℚ), (-24727573445429/30750000000000 : ℚ)]
            pairSlope := ![(696016995722433/759511718750000 : ℚ), (12632045365793/32187500000000 : ℚ), (516051051901/300292968750 : ℚ)]
            pairLower := ![(1811/5152 : ℚ), (1/14 : ℚ), (457/704 : ℚ)]
            pairUpper := ![(489/704 : ℚ), (17/32 : ℚ), (1577/1792 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(657404981727/2500000000000 : ℚ),(2629619926909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4312681970217/10000000000000 : ℚ),(2156340985109/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(594353752629/10000000000000 : ℚ),(59435375263/1000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(622812838139/2000000000000 : ℚ),(389258023837/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3738416974413/10000000000000 : ℚ),(1869208487207/5000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(7081625524791/10000000000000 : ℚ),(885203190599/1250000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-7183040099513/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (18512172442357/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-101847068708760657/388870000000000000 : ℚ), (-13630104007377/515000000000000 : ℚ), (-37174143899960417/45510000000000000 : ℚ)]
            pairSlope := ![(5502204793467151/6076093750000000 : ℚ), (12244001483651/32187500000000 : ℚ), (38394204038267/22221679687500 : ℚ)]
            pairLower := ![(1811/5152 : ℚ), (1/14 : ℚ), (457/704 : ℚ)]
            pairUpper := ![(489/704 : ℚ), (17/32 : ℚ), (1577/1792 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(256537146411/1000000000000 : ℚ),(2565371464111/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4207311918717/10000000000000 : ℚ),(2103655959359/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(282040933367/5000000000000 : ℚ),(112816373347/2000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(76187679509/250000000000 : ℚ),(3047507180361/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(734183374303/2000000000000 : ℚ),(917729217879/2500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54972776501/78125000000 : ℚ),(7036515392129/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-71861148648897/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (202956681852549/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6289212915033917/33460000000000000 : ℚ), (1188133450853/321093750000000 : ℚ), (-6645853748899973/8210000000000000 : ℚ)]
            pairSlope := ![(160156313032419/209125000000000 : ℚ), (75767563953467/321093750000000 : ℚ), (13830168228471/8017578125000 : ℚ)]
            pairLower := ![(253/864 : ℚ), (-1/64 : ℚ), (73/112 : ℚ)]
            pairUpper := ![(227/352 : ℚ), (31/71 : ℚ), (451/512 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1056781597777/5000000000000 : ℚ),(422712639111/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3758457071343/10000000000000 : ℚ),(234903566959/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(362942897877/10000000000000 : ℚ),(181471448939/5000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(764794281003/2500000000000 : ℚ),(3059177124013/10000000000000 : ℚ)⟩, ⟨(1067281623551/10000000000000 : ℚ),(2084534421/19531250000 : ℚ)⟩, ⟨(443739189493/625000000000 : ℚ),(7099827031889/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-28750377775599/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (80340134997661/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-445499979890291/2390000000000000 : ℚ), (36457713824309/10275000000000000 : ℚ), (-1350290073261959/1642000000000000 : ℚ)]
            pairSlope := ![(56249298156051/74687500000000 : ℚ), (72693701506303/321093750000000 : ℚ), (27812756269739/16035156250000 : ℚ)]
            pairLower := ![(253/864 : ℚ), (-1/64 : ℚ), (73/112 : ℚ)]
            pairUpper := ![(227/352 : ℚ), (31/71 : ℚ), (451/512 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2053598412541/10000000000000 : ℚ),(1026799206271/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(146072972723/400000000000 : ℚ),(912956079519/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(341325426381/10000000000000 : ℚ),(170662713191/5000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2992807494343/10000000000000 : ℚ),(374100936793/1250000000000 : ℚ)⟩, ⟨(40958513869/400000000000 : ℚ),(511981423363/5000000000000 : ℚ)⟩, ⟨(7054936311013/10000000000000 : ℚ),(3527468155507/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-137655540736767/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (61119178134129/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-47685976251029/118375000000000 : ℚ), (-10055664501527/110000000000000 : ℚ), (-23362655663861/17265625000000 : ℚ)]
          pairSlope := ![(44330967313677/36992187500000 : ℚ), (204888734103/343750000000 : ℚ), (40628280663861/17265625000000 : ℚ)]
          pairLower := ![(977/2368 : ℚ), (1/6 : ℚ), (1187/1408 : ℚ)]
          pairUpper := ![(13/16 : ℚ), (5/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4048692374609/10000000000000 : ℚ),(404869237461/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5659183160567/10000000000000 : ℚ),(707397895071/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(915977355483/10000000000000 : ℚ),(228994338871/2500000000000 : ℚ)⟩, ⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(98539374057/156250000000 : ℚ),(6306519939649/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-55740500871381/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (122434689022129/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3833584975958317/9470000000000000 : ℚ), (-224917379907/2500000000000 : ℚ), (-460622408071/332031250000 : ℚ)]
          pairSlope := ![(8830494111407/7398437500000 : ℚ), (729095354307/1250000000000 : ℚ), (792653658071/332031250000 : ℚ)]
          pairLower := ![(977/2368 : ℚ), (1/6 : ℚ), (1187/1408 : ℚ)]
          pairUpper := ![(13/16 : ℚ), (5/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1990732173977/5000000000000 : ℚ),(796292869591/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5565213137369/10000000000000 : ℚ),(556521313737/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(219078818077/2500000000000 : ℚ),(876315272309/10000000000000 : ℚ)⟩, ⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(6252909980027/10000000000000 : ℚ),(1563227495007/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-29694497104449/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (320503133789631/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13986669364069319/25525000000000000 : ℚ), (-28044748428217/1030000000000000 : ℚ), (-12679051352493/9648437500000 : ℚ)]
            pairSlope := ![(276862761063823/199414062500000 : ℚ), (12632045365793/32187500000000 : ℚ), (22327488852493/9648437500000 : ℚ)]
            pairLower := ![(757/1472 : ℚ), (1/14 : ℚ), (1161/1408 : ℚ)]
            pairUpper := ![(73/88 : ℚ), (17/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1091709452369/2500000000000 : ℚ),(4366837809477/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2967621609163/5000000000000 : ℚ),(5935243218327/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1660381124677/10000000000000 : ℚ),(830190562339/5000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(5940456572273/10000000000000 : ℚ),(2970228286137/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-60204856372889/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (25717433411703/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14117565046909859/25525000000000000 : ℚ), (-13630104007377/515000000000000 : ℚ), (-25985288764607/19296875000000 : ℚ)]
            pairSlope := ![(276745668028863/199414062500000 : ℚ), (12244001483651/32187500000000 : ℚ), (45282163764607/19296875000000 : ℚ)]
            pairLower := ![(757/1472 : ℚ), (1/14 : ℚ), (1161/1408 : ℚ)]
            pairUpper := ![(73/88 : ℚ), (17/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67192920059/156250000000 : ℚ),(4300346883777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1461217807483/2500000000000 : ℚ),(5844871229933/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1606080063309/10000000000000 : ℚ),(160608006331/1000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(2941719828881/5000000000000 : ℚ),(5883439657763/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-120791583897081/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (281456710828209/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-38490237744890987/93215000000000000 : ℚ), (1188133450853/321093750000000 : ℚ), (-1337455376241/1015625000000 : ℚ)]
            pairSlope := ![(1717911325184967/1456484375000000 : ℚ), (75767563953467/321093750000000 : ℚ), (2353080376241/1015625000000 : ℚ)]
            pairLower := ![(2311/5184 : ℚ), (-1/64 : ℚ), (185/224 : ℚ)]
            pairUpper := ![(17/22 : ℚ), (31/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355269364403/1000000000000 : ℚ),(3552693644031/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5212161311633/10000000000000 : ℚ),(2606080655817/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1128923132259/10000000000000 : ℚ),(56446156613/500000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(5966147926443/10000000000000 : ℚ),(1491536981611/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(1067281623551/10000000000000 : ℚ),(2084534421/19531250000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-48793591979521/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (4499637380029/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-77326677661878003/186430000000000000 : ℚ), (36457713824309/10275000000000000 : ℚ), (-3289400675657/2437500000000 : ℚ)]
            pairSlope := ![(3418752509904897/2912968750000000 : ℚ), (72693701506303/321093750000000 : ℚ), (5726900675657/2437500000000 : ℚ)]
            pairLower := ![(2311/5184 : ℚ), (-1/64 : ℚ), (185/224 : ℚ)]
            pairUpper := ![(17/22 : ℚ), (31/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(871314142491/2500000000000 : ℚ),(697051313993/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5113224295487/10000000000000 : ℚ),(79894129617/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(1084229250827/10000000000000 : ℚ),(271057312707/2500000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(1477339165061/2500000000000 : ℚ),(1181871332049/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(40958513869/400000000000 : ℚ),(511981423363/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 2 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 2 (-5/8 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-23137849597059/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (99430084406763/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1917596333394839/140810000000000000 : ℚ), (90460252292621/1595000000000000 : ℚ), (-465944204378617/695000000000000 : ℚ)]
        pairSlope := ![(277271934241841/1100078125000000 : ℚ), (-5489505390729/79750000000000 : ℚ), (1690030036377/1085937500000 : ℚ)]
        pairLower := ![(-1/19 : ℚ), (-2/5 : ℚ), (23/40 : ℚ)]
        pairUpper := ![(667/1408 : ℚ), (27/92 : ℚ), (83/96 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(680524988147/10000000000000 : ℚ),(170131247037/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(230162232423/1250000000000 : ℚ),(368259571877/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(2244415093641/10000000000000 : ℚ),(1122207546821/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(266037329227/2000000000000 : ℚ),(166273330767/1250000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(6751161857313/10000000000000 : ℚ),(3375580928657/5000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-1812959529197/16000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (7708373082201/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(368560602018313/28162000000000000 : ℚ), (85916363793893/1595000000000000 : ℚ), (-943800001185463/1390000000000000 : ℚ)]
        pairSlope := ![(133589454877043/550039062500000 : ℚ), (-663163136067/9968750000000 : ℚ), (542286932631/347500000000 : ℚ)]
        pairLower := ![(-1/19 : ℚ), (-2/5 : ℚ), (23/40 : ℚ)]
        pairUpper := ![(667/1408 : ℚ), (27/92 : ℚ), (83/96 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32374277307/500000000000 : ℚ),(647485546141/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1751902973227/10000000000000 : ℚ),(437975743307/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(1091582531891/5000000000000 : ℚ),(2183165063783/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(640705934873/5000000000000 : ℚ),(1281411869747/10000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(6702222835707/10000000000000 : ℚ),(1675555708927/2500000000000 : ℚ)⟩] }
    )
    (.split 0 (3/16 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-62535643927409/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (7437976299819/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-59855825591211/554000000000000 : ℚ), (15060843234973/346000000000000 : ℚ), (-2628417351151/2125000000000 : ℚ)]
          pairSlope := ![(33979046453/54101562500 : ℚ), (-10337761886829/432500000000000 : ℚ), (4753417351151/2125000000000 : ℚ)]
          pairLower := ![(19/100 : ℚ), (-1/3 : ℚ), (63/80 : ℚ)]
          pairUpper := ![(111/176 : ℚ), (27/92 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(919641822461/5000000000000 : ℚ),(1839283644923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(860876886553/2500000000000 : ℚ),(3443507546213/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(28221151569/2500000000000 : ℚ),(112884606277/10000000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩, ⟨(327911415553/625000000000 : ℚ),(5246582648849/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(720158097521/2500000000000 : ℚ),(576126478017/2000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-24955089297779/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (73418600773111/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2065045903447523/19390000000000000 : ℚ), (71077460020181/1730000000000000 : ℚ), (-538142574031/425000000000 : ℚ)]
          pairSlope := ![(29822210397529/48475000000000 : ℚ), (-9936572829651/432500000000000 : ℚ), (963142574031/425000000000 : ℚ)]
          pairLower := ![(19/100 : ℚ), (-1/3 : ℚ), (63/80 : ℚ)]
          pairUpper := ![(111/176 : ℚ), (27/92 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1782506378411/10000000000000 : ℚ),(445626594603/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66744182521/200000000000 : ℚ),(3337209126051/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(51944839289/5000000000000 : ℚ),(103889678579/10000000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩, ⟨(1296071782461/2500000000000 : ℚ),(1036857425969/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2814999714717/10000000000000 : ℚ),(1407499857359/5000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-43162154891709/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (147234300722757/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-42607106362947/943750000000000 : ℚ), (867851635219/23125000000000 : ℚ), (-12409732792863/10000000000000 : ℚ)]
          pairSlope := ![(425313489247889/943750000000000 : ℚ), (-8643152217567/74000000000000 : ℚ), (22409732792863/10000000000000 : ℚ)]
          pairLower := ![(2/19 : ℚ), (-2/5 : ℚ), (15/19 : ℚ)]
          pairUpper := ![(49/88 : ℚ), (10/49 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19835549123/156250000000 : ℚ),(1269475143873/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(545312224899/2000000000000 : ℚ),(170410070281/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(5282161517291/10000000000000 : ℚ),(1320540379323/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(257238645593/1250000000000 : ℚ),(411581832949/2000000000000 : ℚ)⟩, ⟨(136921164441/10000000000000 : ℚ),(68460582221/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-3421233228229/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (57734893259021/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-332678438870379/7550000000000000 : ℚ), (26315583348063/740000000000000 : ℚ), (-25409080026403/20000000000000 : ℚ)]
          pairSlope := ![(103353573121579/235937500000000 : ℚ), (-33236463881789/296000000000000 : ℚ), (45409080026403/20000000000000 : ℚ)]
          pairLower := ![(2/19 : ℚ), (-2/5 : ℚ), (15/19 : ℚ)]
          pairUpper := ![(49/88 : ℚ), (10/49 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7636681313/62500000000 : ℚ),(1221869010081/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(524862665991/2000000000000 : ℚ),(656078332489/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(208803873573/400000000000 : ℚ),(2610048419663/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(999267760641/5000000000000 : ℚ),(1998535521283/10000000000000 : ℚ)⟩, ⟨(15807776717/1250000000000 : ℚ),(126462213737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-2489035187313/8000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (185368933572777/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-975324059406581/9588800000000000 : ℚ), (-52361599864179/2090000000000000 : ℚ), (-44462410418590677/49835000000000000 : ℚ)]
            pairSlope := ![(169638003344223/299650000000000 : ℚ), (233029054127811/731500000000000 : ℚ), (71056234174673/38933593750000 : ℚ)]
            pairLower := ![(163/800 : ℚ), (7/85 : ℚ), (1767/2560 : ℚ)]
            pairUpper := ![(1487/2592 : ℚ), (21/46 : ℚ), (2177/2432 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(915086465923/5000000000000 : ℚ),(1830172931847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27462064233/80000000000 : ℚ),(1716379014563/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(136321252291/10000000000000 : ℚ),(34080313073/2500000000000 : ℚ)⟩, ⟨(1476534577/1250000000000 : ℚ),(11812276617/10000000000000 : ℚ)⟩, ⟨(367528292861/1000000000000 : ℚ),(3675282928611/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1115308794937/5000000000000 : ℚ),(17844940719/80000000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(7415084727277/10000000000000 : ℚ),(3707542363639/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-24829193345611/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (73182681626703/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4792721222478933/47944000000000000 : ℚ), (-10117225732187/418000000000000 : ℚ), (-90488763332781781/99670000000000000 : ℚ)]
            pairSlope := ![(165531474269451/299650000000000 : ℚ), (56062984494287/182875000000000 : ℚ), (71560584576597/38933593750000 : ℚ)]
            pairLower := ![(163/800 : ℚ), (7/85 : ℚ), (1767/2560 : ℚ)]
            pairUpper := ![(1487/2592 : ℚ), (21/46 : ℚ), (2177/2432 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1773513810399/10000000000000 : ℚ),(2216892263/12500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1663242764243/5000000000000 : ℚ),(3326485528487/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(125897888933/10000000000000 : ℚ),(62948944467/5000000000000 : ℚ)⟩, ⟨(1303249531/1250000000000 : ℚ),(10425996249/10000000000000 : ℚ)⟩, ⟨(3607784650753/10000000000000 : ℚ),(1803892325377/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33898380261/156250000000 : ℚ),(433899267341/2000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(921766400927/1250000000000 : ℚ),(7374131207417/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-56657625940089/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (34948862288271/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52724769871762433/413470000000000000 : ℚ), (8860353433021/690000000000000 : ℚ), (-15011089599098421/18410000000000000 : ℚ)]
            pairSlope := ![(2029069534319113/3230234375000000 : ℚ), (4009421285207/28750000000000 : ℚ), (24913053774849/14382812500000 : ℚ)]
            pairLower := ![(1225/5216 : ℚ), (-1/12 : ℚ), (419/640 : ℚ)]
            pairUpper := ![(419/704 : ℚ), (14/39 : ℚ), (4289/4864 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(833200381471/5000000000000 : ℚ),(1666400762943/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404500720929/1250000000000 : ℚ),(3236005767433/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5001450499/250000000000 : ℚ),(200058019961/10000000000000 : ℚ)⟩, ⟨(6097904801/5000000000000 : ℚ),(12195809603/10000000000000 : ℚ)⟩, ⟨(3982923319/12500000000 : ℚ),(3186338655201/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1231690769221/5000000000000 : ℚ),(2463381538443/10000000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(7119978724913/10000000000000 : ℚ),(3559989362457/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-22568152088227/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (68868476587317/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-812175410699409/6460468750000000 : ℚ), (8372217394159/690000000000000 : ℚ), (-1906434420580757/2301250000000000 : ℚ)]
            pairSlope := ![(397008179797559/646046875000000 : ℚ), (3814513006811/28750000000000 : ℚ), (25053209047207/14382812500000 : ℚ)]
            pairLower := ![(1225/5216 : ℚ), (-1/12 : ℚ), (419/640 : ℚ)]
            pairUpper := ![(419/704 : ℚ), (14/39 : ℚ), (4289/4864 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1612010863443/10000000000000 : ℚ),(403002715861/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3130385299423/10000000000000 : ℚ),(97824540607/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(186078369291/10000000000000 : ℚ),(46519592323/2500000000000 : ℚ)⟩, ⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩, ⟨(3119562095009/10000000000000 : ℚ),(311956209501/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2400290191921/10000000000000 : ℚ),(1200145095961/5000000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(884416493071/1250000000000 : ℚ),(7075331944569/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-37464412148497/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (134678021036211/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-142626925366231/2780000000000000 : ℚ), (63985949303577/4247500000000000 : ℚ), (-6638375385437549/8110000000000000 : ℚ)]
            pairSlope := ![(272355353774537/695000000000000 : ℚ), (7993083066437/106187500000000 : ℚ), (219849442729773/126718750000000 : ℚ)]
            pairLower := ![(11/76 : ℚ), (-11/80 : ℚ), (25/38 : ℚ)]
            pairUpper := ![(21/44 : ℚ), (29/98 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(550947237477/5000000000000 : ℚ),(220378894991/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623509356649/2500000000000 : ℚ),(2494037426597/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1357281311391/10000000000000 : ℚ),(42415040981/312500000000 : ℚ)⟩, ⟨(373391295931/10000000000000 : ℚ),(93347823983/2500000000000 : ℚ)⟩, ⟨(7085667762029/10000000000000 : ℚ),(708566776203/1000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-118473134811/640000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (52672932662559/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-138654201017751/2780000000000000 : ℚ), (238891276632203/16990000000000000 : ℚ), (-6745014906901887/8110000000000000 : ℚ)]
            pairSlope := ![(263098305369031/695000000000000 : ℚ), (3780907279499/53093750000000 : ℚ), (221093726644749/126718750000000 : ℚ)]
            pairLower := ![(11/76 : ℚ), (-11/80 : ℚ), (25/38 : ℚ)]
            pairUpper := ![(21/44 : ℚ), (29/98 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42311833861/400000000000 : ℚ),(528897923263/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1197112105967/5000000000000 : ℚ),(478844842387/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(654000686977/5000000000000 : ℚ),(261600274791/2000000000000 : ℚ)⟩, ⟨(43917013507/1250000000000 : ℚ),(351336108057/10000000000000 : ℚ)⟩, ⟨(7040606281239/10000000000000 : ℚ),(176015157031/250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-55244470013383/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (171987263310969/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-295614946218377/2525000000000000 : ℚ), (1519674083451/1235600000000000 : ℚ), (-204813728411981/226250000000000 : ℚ)]
            pairSlope := ![(90188437050877/157812500000000 : ℚ), (3795728251581/19306250000000 : ℚ), (208145318994591/113125000000000 : ℚ)]
            pairLower := ![(37/152 : ℚ), (-1/160 : ℚ), (53/76 : ℚ)]
            pairUpper := ![(6/11 : ℚ), (19/49 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1624837353333/10000000000000 : ℚ),(812418676667/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3184949320573/10000000000000 : ℚ),(1592474660287/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(352603769/16000000000 : ℚ),(110188677813/5000000000000 : ℚ)⟩, ⟨(699449/625000000000 : ℚ),(2238237/2000000000000 : ℚ)⟩, ⟨(3778749900619/10000000000000 : ℚ),(188937495031/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩, ⟨(387324804937/5000000000000 : ℚ),(6197196879/80000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-21994966182893/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (2710007961353/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-290644896661999/2525000000000000 : ℚ), (36228121131717/30890000000000000 : ℚ), (-833864710103649/905000000000000 : ℚ)]
            pairSlope := ![(351751208469771/631250000000000 : ℚ), (4525162416159/24132812500000 : ℚ), (209669238918753/113125000000000 : ℚ)]
            pairLower := ![(37/152 : ℚ), (-1/160 : ℚ), (53/76 : ℚ)]
            pairUpper := ![(6/11 : ℚ), (19/49 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785534506531/5000000000000 : ℚ),(1571069013063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3079554501537/10000000000000 : ℚ),(1539777250769/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(102672675363/5000000000000 : ℚ),(205345350727/10000000000000 : ℚ)⟩, ⟨(2170751/2500000000000 : ℚ),(1736601/2000000000000 : ℚ)⟩, ⟨(742251798013/2000000000000 : ℚ),(1855629495033/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩, ⟨(184702677533/2500000000000 : ℚ),(738810710133/10000000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-17607087818263/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (230628848268969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-19703058165071901/103010000000000000 : ℚ), (-1201682528529/410000000000000 : ℚ), (-420520930859/309765625000 : ℚ)]
          pairSlope := ![(5218785133009821/6438125000000000 : ℚ), (13842859183181/51250000000000 : ℚ), (730286555859/309765625000 : ℚ)]
          pairLower := ![(83/304 : ℚ), (1/92 : ℚ), (4327/5120 : ℚ)]
          pairUpper := ![(56/81 : ℚ), (21/46 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2589277620331/10000000000000 : ℚ),(647319405083/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4270904597573/10000000000000 : ℚ),(2135452298787/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(12465591/2500000000000 : ℚ),(9972473/2000000000000 : ℚ)⟩, ⟨(198392725647/312500000000 : ℚ),(1269713444141/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-35354084100591/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (91637976033329/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19570693181369639/103010000000000000 : ℚ), (-1155824285437/410000000000000 : ℚ), (-2155797396193/1548828125000 : ℚ)]
          pairSlope := ![(2571980278704813/3219062500000000 : ℚ), (26621464083473/102500000000000 : ℚ), (3704625521193/1548828125000 : ℚ)]
          pairLower := ![(83/304 : ℚ), (1/92 : ℚ), (4327/5120 : ℚ)]
          pairUpper := ![(56/81 : ℚ), (21/46 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2525291721469/10000000000000 : ℚ),(252529172147/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4165362546969/10000000000000 : ℚ),(416536254697/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(39772553/10000000000000 : ℚ),(19886277/5000000000000 : ℚ)⟩, ⟨(3147687239403/5000000000000 : ℚ),(6295374478807/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-96607004235707/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (244523084728527/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4855835848078153/16148750000000000 : ℚ), (8860353433021/690000000000000 : ℚ), (-175303723713/132812500000 : ℚ)]
            pairSlope := ![(31117682805077/31540527343750 : ℚ), (4009421285207/28750000000000 : ℚ), (308116223713/132812500000 : ℚ)]
            pairLower := ![(3945/10432 : ℚ), (-1/12 : ℚ), (1059/1280 : ℚ)]
            pairUpper := ![(63/88 : ℚ), (14/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2841382477519/10000000000000 : ℚ),(35517280969/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18112821091/40000000000 : ℚ),(4528205272751/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(723993152583/10000000000000 : ℚ),(90499144073/1250000000000 : ℚ)⟩, ⟨(6097904801/5000000000000 : ℚ),(12195809603/10000000000000 : ℚ)⟩, ⟨(599448909173/1000000000000 : ℚ),(5994489091731/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-38863142332529/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (97326020575201/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-38815310217232361/129190000000000000 : ℚ), (8372217394159/690000000000000 : ℚ), (-2335488355523/1726562500000 : ℚ)]
            pairSlope := ![(2957841821082511/3027890625000000 : ℚ), (3814513006811/28750000000000 : ℚ), (4062050855523/1726562500000 : ℚ)]
            pairLower := ![(3945/10432 : ℚ), (-1/12 : ℚ), (1059/1280 : ℚ)]
            pairUpper := ![(63/88 : ℚ), (14/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(693984684509/2500000000000 : ℚ),(2775938738037/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(884782005229/2000000000000 : ℚ),(2211955013073/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(68963362757/1000000000000 : ℚ),(689633627571/10000000000000 : ℚ)⟩, ⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩, ⟨(1484487286119/2500000000000 : ℚ),(5937949144477/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-15144383734087/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (41951087995059/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-525243213141019/2509250000000000 : ℚ), (87540088202637/5870000000000000 : ℚ), (-43007672198987/32500000000000 : ℚ)]
            pairSlope := ![(1270099807484057/1568281250000000 : ℚ), (1088493505393/14675000000000 : ℚ), (75507672198987/32500000000000 : ℚ)]
            pairLower := ![(817/2624 : ℚ), (-11/80 : ℚ), (63/76 : ℚ)]
            pairUpper := ![(29/44 : ℚ), (5/17 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2227115255011/10000000000000 : ℚ),(556778813753/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1942179999771/5000000000000 : ℚ),(3884359999543/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(107087114969/2500000000000 : ℚ),(428348459877/10000000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(3012955994763/5000000000000 : ℚ),(6025911989527/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩, ⟨(7345763123/200000000000 : ℚ),(367288156151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-30324377146963/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (83111919953161/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20870028099504253/100370000000000000 : ℚ), (1276289123999/91718750000000 : ℚ), (-44076581314981/32500000000000 : ℚ)]
            pairSlope := ![(1250861898990363/1568281250000000 : ℚ), (205902227019/2935000000000 : ℚ), (76576581314981/32500000000000 : ℚ)]
            pairLower := ![(817/2624 : ℚ), (-11/80 : ℚ), (63/76 : ℚ)]
            pairUpper := ![(29/44 : ℚ), (5/17 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2166026939067/10000000000000 : ℚ),(541506734767/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151112581733/400000000000 : ℚ),(1888907271663/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(404073268893/10000000000000 : ℚ),(202036634447/5000000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(1193930723/2000000000 : ℚ),(5969653615001/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩, ⟨(345488008527/10000000000000 : ℚ),(21593000533/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![1/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/2,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart003
end

section
namespace HlawkaHalfFarEta12CoverPart005
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/4 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-83336336919/8000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (21837828153483/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(372838408314069/8710000000000000 : ℚ), (54518840049871/1969000000000000 : ℚ), (-267895057576967/890000000000000 : ℚ)]
          pairSlope := ![(-28126697450733/108875000000000 : ℚ), (1958510206503/76914062500000 : ℚ), (7352962600833/6953125000000 : ℚ)]
          pairLower := ![(-9/17 : ℚ), (-7/29 : ℚ), (1/3 : ℚ)]
          pairUpper := ![(11/76 : ℚ), (37/128 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61276718321/10000000000000 : ℚ),(30638359161/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50550528133/1250000000000 : ℚ),(80880845013/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(897868410409/5000000000000 : ℚ),(1795736820819/10000000000000 : ℚ)⟩, ⟨(215422029813/10000000000000 : ℚ),(107711014907/5000000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-780634111821/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (8095848189341/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(179458191539007/4355000000000000 : ℚ), (127608855145741/4922500000000000 : ℚ), (-53638530085551/178000000000000 : ℚ)]
          pairSlope := ![(-272995396389821/1088750000000000 : ℚ), (1867010130633/76914062500000 : ℚ), (7302523813437/6953125000000 : ℚ)]
          pairLower := ![(-9/17 : ℚ), (-7/29 : ℚ), (1/3 : ℚ)]
          pairUpper := ![(11/76 : ℚ), (37/128 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27879789707/5000000000000 : ℚ),(11151915883/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73598619903/2000000000000 : ℚ),(91998274879/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1739531779049/10000000000000 : ℚ),(34790635581/200000000000 : ℚ)⟩, ⟨(200643509619/10000000000000 : ℚ),(10032175481/500000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-4839225484771/200000000000000 : ℚ), (-17/10 : ℚ), (-8272219203/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (37124002830627/200000000000000 : ℚ), (27/10 : ℚ), (672005392227/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(794724256855241/48415000000000000 : ℚ), (168471692161/5000000000000 : ℚ), (-2287094425190339/26630000000000000 : ℚ)]
            pairSlope := ![(-44077290588903/189121093750000 : ℚ), (-30049678309/125000000000 : ℚ), (7318750368891/13002929687500 : ℚ)]
            pairLower := ![(-6/13 : ℚ), (-1/2 : ℚ), (1/6 : ℚ)]
            pairUpper := ![(95/1408 : ℚ), (1/8 : ℚ), (1229/2048 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243300563/10000000000000 : ℚ),(60825141/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(6874815339/100000000000 : ℚ),(687481533901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124445443/100000000000 : ℚ),(12444544301/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1239827670757/10000000000000 : ℚ),(619913835379/5000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6896465473/10000000000000 : ℚ),(3448232737/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2518832060899/10000000000000 : ℚ),(25188320609/100000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-1841733435357/80000000000000 : ℚ), (-7/4 : ℚ), (-2797881769/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (13979302840701/80000000000000 : ℚ), (11/4 : ℚ), (224884687269/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1524035788708533/96830000000000000 : ℚ), (808949479319/25000000000000 : ℚ), (-280888652249959/3328750000000000 : ℚ)]
            pairSlope := ![(-21213772743163/94560546875000 : ℚ), (-1453661377533/6250000000000 : ℚ), (1787156146428/3250732421875 : ℚ)]
            pairLower := ![(-6/13 : ℚ), (-1/2 : ℚ), (1/6 : ℚ)]
            pairUpper := ![(95/1408 : ℚ), (1/8 : ℚ), (1229/2048 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24981087/1250000000000 : ℚ),(199848697/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(127084571279/2000000000000 : ℚ),(158855714099/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10222031239/10000000000000 : ℚ),(255550781/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(596405615659/5000000000000 : ℚ),(1192811231319/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(602674219/1000000000000 : ℚ),(6026742191/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2455332481351/10000000000000 : ℚ),(306916560169/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-35612548477049/200000000000000 : ℚ), (-17/10 : ℚ), (-1494012359007/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (26089447278537/40000000000000 : ℚ), (27/10 : ℚ), (17712431798931/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(335269309954031/12192500000000000 : ℚ), (168471692161/5000000000000 : ℚ), (-1130926404296571/3670000000000000 : ℚ)]
            pairSlope := ![(-4980611176827/76203125000000 : ℚ), (-30049678309/125000000000 : ℚ), (905386310219/895996093750 : ℚ)]
            pairLower := ![(-17/52 : ℚ), (-1/2 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(145/704 : ℚ), (1/8 : ℚ), (751/1024 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43941539969/10000000000000 : ℚ),(4394153997/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(2415689562827/10000000000000 : ℚ),(603922390707/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82001999069/2500000000000 : ℚ),(328007996277/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(140361314361/10000000000000 : ℚ),(70180657181/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2164651323707/5000000000000 : ℚ),(865860529483/2000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-14063917908079/80000000000000 : ℚ), (-7/4 : ℚ), (-556356095859/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (50970389741447/80000000000000 : ℚ), (11/4 : ℚ), (6526144027183/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1259097094014143/48770000000000000 : ℚ), (808949479319/25000000000000 : ℚ), (-282697400742139/917500000000000 : ℚ)]
            pairSlope := ![(-11882925370459/190507812500000 : ℚ), (-1453661377533/6250000000000 : ℚ), (3588816432289/3583984375000 : ℚ)]
            pairLower := ![(-17/52 : ℚ), (-1/2 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(145/704 : ℚ), (1/8 : ℚ), (751/1024 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39739721131/10000000000000 : ℚ),(9934930283/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(1158417948669/5000000000000 : ℚ),(2316835897339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148321455163/5000000000000 : ℚ),(296642910327/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(64849584499/5000000000000 : ℚ),(129699168999/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1065675434387/2500000000000 : ℚ),(4262701737549/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-11826701867/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (2318513903883/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11981167076433/925000000000000 : ℚ), (39893131851/1750000000000 : ℚ), (-90634420223297/290000000000000 : ℚ)]
          pairSlope := ![(-1487665510821/3613281250000 : ℚ), (-1119525523911/8750000000000 : ℚ), (1214340719509/1132812500000 : ℚ)]
          pairLower := ![(-11/18 : ℚ), (-3/8 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(1/32 : ℚ), (19/136 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1739220861/10000000000000 : ℚ),(869610431/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5366930333/1250000000000 : ℚ),(8587088533/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2645601853361/10000000000000 : ℚ),(1322800926681/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-20742433737/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (804665840627/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(729969364179/57812500000000 : ℚ), (15078449846531/700000000000000 : ℚ), (-22693216625079/72500000000000 : ℚ)]
          pairSlope := ![(-23224740285843/57812500000000 : ℚ), (-10697840507223/87500000000000 : ℚ), (38602447581/36250000000 : ℚ)]
          pairLower := ![(-11/18 : ℚ), (-3/8 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(1/32 : ℚ), (19/136 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185200301/1250000000000 : ℚ),(1481602409/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9143930007/2500000000000 : ℚ),(36575720029/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2581252532847/10000000000000 : ℚ),(161328283303/625000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-294964005851/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-6377500377387/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-343785429671/101250000000000 : ℚ), (-14282528599931/250000000000000 : ℚ), (-118783533460029/934000000000000 : ℚ)]
            pairSlope := ![(-465872512369/1265625000000 : ℚ), (-15193693630731/31250000000000 : ℚ), (26865950650469/36484375000000 : ℚ)]
            pairLower := ![(-11/20 : ℚ), (-4/7 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-13/1408 : ℚ), (-1/8 : ℚ), (635/896 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1735082387/2000000000000 : ℚ),(271106623/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2952546471/250000000000 : ℚ),(118101858841/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1990578282919/10000000000000 : ℚ),(49764457073/250000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16046853/5000000000000 : ℚ),(32093707/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3946911897199/10000000000000 : ℚ),(9867279743/25000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-106590821649/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-456048548989/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-31369718030117/9517500000000000 : ℚ), (-1397142076283/25000000000000 : ℚ), (-29407658928649/233500000000000 : ℚ)]
            pairSlope := ![(-5312811190973/14871093750000 : ℚ), (-2958521733671/6250000000000 : ℚ), (26455594712757/36484375000000 : ℚ)]
            pairLower := ![(-11/20 : ℚ), (-4/7 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-13/1408 : ℚ), (-1/8 : ℚ), (635/896 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1903407529/2500000000000 : ℚ),(7613630117/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103647397497/10000000000000 : ℚ),(51823698749/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1931956733587/10000000000000 : ℚ),(482989183397/2500000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5078283/2000000000000 : ℚ),(3173927/1250000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1939772161607/5000000000000 : ℚ),(775908864643/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-31629910211/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (1563568311339/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(13744271808251/765000000000000 : ℚ), (-27590800736619/13495000000000000 : ℚ), (-431196350723037/2128750000000000 : ℚ)]
            pairSlope := ![(-407454901469/2390625000000 : ℚ), (-200294205497323/843437500000000 : ℚ), (14500926297109/16630859375000 : ℚ)]
            pairLower := ![(-259/640 : ℚ), (-95/224 : ℚ), (135/512 : ℚ)]
            pairUpper := ![(67/704 : ℚ), (-1/116 : ℚ), (331/448 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37211659/400000000000 : ℚ),(232572869/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3619371091/1250000000000 : ℚ),(28954968729/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43470380097/500000000000 : ℚ),(869407601941/10000000000000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(273446444177/10000000000000 : ℚ),(136723222089/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17456444323/10000000000000 : ℚ),(4364111081/2500000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(4416568243351/10000000000000 : ℚ),(552071030419/1250000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-10967101807/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (21456089369/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(16693269059791/977500000000000 : ℚ), (-13219359494629/6747500000000000 : ℚ), (-3433572198414573/17030000000000000 : ℚ)]
            pairSlope := ![(-498323867151/3054687500000 : ℚ), (-5996450649889/26357421875000 : ℚ), (14330461504387/16630859375000 : ℚ)]
            pairLower := ![(-259/640 : ℚ), (-95/224 : ℚ), (135/512 : ℚ)]
            pairUpper := ![(67/704 : ℚ), (-1/116 : ℚ), (331/448 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(783364413/10000000000000 : ℚ),(391682207/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24381919737/10000000000000 : ℚ),(12190959869/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(830958668601/10000000000000 : ℚ),(415479334301/5000000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(127907342269/5000000000000 : ℚ),(255814684539/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15519613263/10000000000000 : ℚ),(969975829/625000000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(217511612861/500000000000 : ℚ),(4350232257221/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (3/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (3/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-17110771328357/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (82224776254581/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1026868805952707/17970000000000000 : ℚ), (54518840049871/1969000000000000 : ℚ), (-1992272114743/2000000000000 : ℚ)]
        pairSlope := ![(77956047736739/1123125000000000 : ℚ), (1958510206503/76914062500000 : ℚ), (3992272114743/2000000000000 : ℚ)]
        pairLower := ![(-5/17 : ℚ), (-7/29 : ℚ), (2/3 : ℚ)]
        pairUpper := ![(61/152 : ℚ), (37/128 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125814495061/2500000000000 : ℚ),(100651596049/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1522681041751/10000000000000 : ℚ),(190335130219/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(7345763123/200000000000 : ℚ),(367288156151/10000000000000 : ℚ)⟩, ⟨(215422029813/10000000000000 : ℚ),(107711014907/5000000000000 : ℚ)⟩, ⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-6666191606813/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (31694996479179/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(60964708122391/1123125000000000 : ℚ), (127608855145741/4922500000000000 : ℚ), (-10162827380441/10000000000000 : ℚ)]
        pairSlope := ![(37675546479803/561562500000000 : ℚ), (1867010130633/76914062500000 : ℚ), (20162827380441/10000000000000 : ℚ)]
        pairLower := ![(-5/17 : ℚ), (-7/29 : ℚ), (2/3 : ℚ)]
        pairUpper := ![(61/152 : ℚ), (37/128 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238078271671/5000000000000 : ℚ),(476156543343/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45021301817/312500000000 : ℚ),(288136331629/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345488008527/10000000000000 : ℚ),(21593000533/625000000000 : ℚ)⟩, ⟨(200643509619/10000000000000 : ℚ),(10032175481/500000000000 : ℚ)⟩, ⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-7912042927273/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (10118561205807/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(181067808767561/6550000000000000 : ℚ), (168471692161/5000000000000 : ℚ), (-11931418639480489/17410000000000000 : ℚ)]
          pairSlope := ![(10631415658721/127929687500000 : ℚ), (-30049678309/125000000000 : ℚ), (13387615922247/8500976562500 : ℚ)]
          pairLower := ![(-5/26 : ℚ), (-1/2 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(485/1408 : ℚ), (1/8 : ℚ), (1775/2048 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116353572459/5000000000000 : ℚ),(232707144919/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117112976919/1250000000000 : ℚ),(936903815353/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(58312408083/5000000000000 : ℚ),(116624816167/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4396079691/78125000000 : ℚ),(562698200449/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1359172845779/2000000000000 : ℚ),(212370757153/312500000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-3038739624813/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (3845062642091/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(127752379239769/4912500000000000 : ℚ), (808949479319/25000000000000 : ℚ), (-1511024220666127/2176250000000000 : ℚ)]
          pairSlope := ![(30466217595671/383789062500000 : ℚ), (-1453661377533/6250000000000 : ℚ), (537137171619/340039062500 : ℚ)]
          pairLower := ![(-5/26 : ℚ), (-1/2 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(485/1408 : ℚ), (1/8 : ℚ), (1775/2048 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108526415171/5000000000000 : ℚ),(217052830343/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(436938936601/5000000000000 : ℚ),(873877873203/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(107396667379/10000000000000 : ℚ),(5369833369/500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(533497612773/10000000000000 : ℚ),(266748806387/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(210857054589/312500000000 : ℚ),(6747425746849/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-28079676840799/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (22463643974139/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-929058514163/135000000000000 : ℚ), (969680393927/34000000000000 : ℚ), (-3892193008657/3125000000000 : ℚ)]
            pairSlope := ![(2568473554009/8437500000000 : ℚ), (-4228809748691/21250000000000 : ℚ), (7017193008657/3125000000000 : ℚ)]
            pairLower := ![(1/44 : ℚ), (-5/11 : ℚ), (19/24 : ℚ)]
            pairUpper := ![(85/176 : ℚ), (1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825872848257/10000000000000 : ℚ),(412936424129/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039983517321/5000000000000 : ℚ),(2079967034643/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(594879175437/5000000000000 : ℚ),(9518066807/80000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-11040380994521/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (43694016619781/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-74713631393/11250000000000 : ℚ), (1736917443749/63750000000000 : ℚ), (-3984895650151/3125000000000 : ℚ)]
            pairSlope := ![(1651182969887/5625000000000 : ℚ), (-12220116222721/63750000000000 : ℚ), (7109895650151/3125000000000 : ℚ)]
            pairLower := ![(1/44 : ℚ), (-5/11 : ℚ), (19/24 : ℚ)]
            pairUpper := ![(85/176 : ℚ), (1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24643707577/312500000000 : ℚ),(157719728493/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397218332907/2000000000000 : ℚ),(248261458067/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(1143767172831/10000000000000 : ℚ),(35742724151/312500000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-16835075019411/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (81388109071377/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(5099757167403/445000000000000 : ℚ), (9447187805637/610000000000000 : ℚ), (-43769929895099/35000000000000 : ℚ)]
            pairSlope := ![(63682746028187/333750000000000 : ℚ), (-16885514742393/61000000000000 : ℚ), (78769929895099/35000000000000 : ℚ)]
            pairLower := ![(-3/52 : ℚ), (-1/2 : ℚ), (27/34 : ℚ)]
            pairUpper := ![(9/22 : ℚ), (3/55 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19805970611/400000000000 : ℚ),(123787316319/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60287488201/400000000000 : ℚ),(753593602513/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4518750471/10000000000000 : ℚ),(564843809/1250000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1341618678013/2500000000000 : ℚ),(5366474712053/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(895186527089/10000000000000 : ℚ),(89518652709/1000000000000 : ℚ)⟩, ⟨(1941860959/5000000000000 : ℚ),(3883721919/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-6556810340917/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (31363052601573/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(13654884741/1250000000000 : ℚ), (9103745643099/610000000000000 : ℚ), (-4481542749883/3500000000000 : ℚ)]
            pairSlope := ![(1369172860913/7500000000000 : ℚ), (-16314659375179/61000000000000 : ℚ), (7981542749883/3500000000000 : ℚ)]
            pairLower := ![(-3/52 : ℚ), (-1/2 : ℚ), (27/34 : ℚ)]
            pairUpper := ![(9/22 : ℚ), (3/55 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234171797889/5000000000000 : ℚ),(468343595779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1425593300071/10000000000000 : ℚ),(178199162509/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1959044313/5000000000000 : ℚ),(3918088627/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(5304974853009/10000000000000 : ℚ),(530497485301/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34242425537/400000000000 : ℚ),(428030319213/5000000000000 : ℚ)⟩, ⟨(419755183/1250000000000 : ℚ),(671608293/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-4222413663841/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (34069928958927/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(4006113883147/80000000000000 : ℚ), (39893131851/1750000000000 : ℚ), (-235820221243/234375000000 : ℚ)]
        pairSlope := ![(-2111468175003/20000000000000 : ℚ), (-1119525523911/8750000000000 : ℚ), (470195221243/234375000000 : ℚ)]
        pairLower := ![(-5/12 : ℚ), (-3/8 : ℚ), (43/64 : ℚ)]
        pairUpper := ![(1/4 : ℚ), (19/136 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12418863717/1000000000000 : ℚ),(124188637171/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12618492207/200000000000 : ℚ),(630924610351/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(470326719259/5000000000000 : ℚ),(940653438519/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-1602932064829/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (511876698267/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(380595233731/8000000000000 : ℚ), (15078449846531/700000000000000 : ℚ), (-40104302817/39062500000 : ℚ)]
        pairSlope := ![(-1019092692171/10000000000000 : ℚ), (-10697840507223/87500000000000 : ℚ), (79166802817/39062500000 : ℚ)]
        pairLower := ![(-5/12 : ℚ), (-3/8 : ℚ), (43/64 : ℚ)]
        pairUpper := ![(1/4 : ℚ), (19/136 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57247573743/5000000000000 : ℚ),(114495147487/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145419516553/2500000000000 : ℚ),(581678066213/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(450182998617/5000000000000 : ℚ),(180073199447/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-20601979113187/40000000000000 : ℚ), (-17/10 : ℚ), (-79453585289/40000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (50921108396307/40000000000000 : ℚ), (27/10 : ℚ), (1538511395499/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3882853226983/243500000000000 : ℚ), (-14282528599931/250000000000000 : ℚ), (-1604427865377163/2335000000000000 : ℚ)]
            pairSlope := ![(-376340322941/3804687500000 : ℚ), (-15193693630731/31250000000000 : ℚ), (5726127455027/3648437500000 : ℚ)]
            pairLower := ![(-13/40 : ℚ), (-4/7 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(351/2816 : ℚ), (-1/8 : ℚ), (1531/1792 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(3029702810761/10000000000000 : ℚ),(1514851405381/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1460543847/1250000000000 : ℚ),(11684350777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2357458722051/5000000000000 : ℚ),(4714917444103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71227379421/5000000000000 : ℚ),(142454758843/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(480933550067/10000000000000 : ℚ),(120233387517/2500000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4520964233/1250000000000 : ℚ),(7233542773/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3268815471543/5000000000000 : ℚ),(6537630943087/10000000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-41488177965623/80000000000000 : ℚ), (-7/4 : ℚ), (-144354060127/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (101459582415257/80000000000000 : ℚ), (11/4 : ℚ), (2765642394669/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(36425129380281/2435000000000000 : ℚ), (-1397142076283/25000000000000 : ℚ), (-40634132107337/58375000000000 : ℚ)]
            pairSlope := ![(-2321333359257/24730468750000 : ℚ), (-2958521733671/6250000000000 : ℚ), (1435633048451/912109375000 : ℚ)]
            pairLower := ![(-13/40 : ℚ), (-4/7 : ℚ), (19/32 : ℚ)]
            pairUpper := ![(351/2816 : ℚ), (-1/8 : ℚ), (1531/1792 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(2963441283257/10000000000000 : ℚ),(1481720641629/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10311004293/10000000000000 : ℚ),(5155502147/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(4611799200693/10000000000000 : ℚ),(2305899600347/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125711017939/10000000000000 : ℚ),(6285550897/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(454652143229/10000000000000 : ℚ),(45465214323/1000000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(6518306491/2000000000000 : ℚ),(4073941557/1250000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(6486378086099/10000000000000 : ℚ),(64863780861/100000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-118943196148891/200000000000000 : ℚ), (-17/10 : ℚ), (-2948136063677/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (278737200129141/200000000000000 : ℚ), (27/10 : ℚ), (27173192168223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(84368138955573/5857000000000000 : ℚ), (-27590800736619/13495000000000000 : ℚ), (-12999070184080853/17030000000000000 : ℚ)]
            pairSlope := ![(148386938161/22878906250000 : ℚ), (-200294205497323/843437500000000 : ℚ), (1385553586823/831542968750 : ℚ)]
            pairLower := ![(-257/1280 : ℚ), (-95/224 : ℚ), (647/1024 : ℚ)]
            pairUpper := ![(303/1408 : ℚ), (-1/116 : ℚ), (779/896 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(699665859699/2000000000000 : ℚ),(54661395289/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1354841941/156250000000 : ℚ),(3468395369/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(5161800002391/10000000000000 : ℚ),(645225000299/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251603631187/5000000000000 : ℚ),(4025658099/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(131024501167/10000000000000 : ℚ),(8189031323/625000000000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(361860924061/1250000000000 : ℚ),(2894887392489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(158003944469/10000000000000 : ℚ),(15800394447/1000000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(1713402981567/2500000000000 : ℚ),(6853611926269/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-9606643939891/16000000000000 : ℚ), (-7/4 : ℚ), (-1111764307931/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (111372208047441/80000000000000 : ℚ), (11/4 : ℚ), (10138779228677/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(195008048277101/14642500000000000 : ℚ), (-13219359494629/6747500000000000 : ℚ), (-2638418581350029/3406000000000000 : ℚ)]
            pairSlope := ![(279452099113/45757812500000 : ℚ), (-5996450649889/26357421875000 : ℚ), (13918238794131/8315429687500 : ℚ)]
            pairLower := ![(-257/1280 : ℚ), (-95/224 : ℚ), (647/1024 : ℚ)]
            pairUpper := ![(303/1408 : ℚ), (-1/116 : ℚ), (779/896 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79411736279/10000000000000 : ℚ),(1985293407/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1012474618613/2000000000000 : ℚ),(2531186546533/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(460853601303/10000000000000 : ℚ),(57606700163/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60458682229/5000000000000 : ℚ),(120917364459/10000000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(1414594272711/5000000000000 : ℚ),(2829188545423/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(146322100741/10000000000000 : ℚ),(73161050371/5000000000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(850728525111/1250000000000 : ℚ),(6805828200889/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-241394119084253/200000000000000 : ℚ), (-17/10 : ℚ), (-3606664824759/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (435246159152169/200000000000000 : ℚ), (27/10 : ℚ), (1234041959817/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(650191487037/32382812500000 : ℚ), (-14282528599931/250000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(146514525597/6476562500000 : ℚ), (-15193693630731/31250000000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(-17/80 : ℚ), (-4/7 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(91/352 : ℚ), (-1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(443739189493/625000000000 : ℚ),(7099827031889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106078377197/10000000000000 : ℚ),(53039188599/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(8060114058373/10000000000000 : ℚ),(4030057029187/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(571315722137/10000000000000 : ℚ),(285657861069/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152710578671/10000000000000 : ℚ),(9544411167/625000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(259266597287/10000000000000 : ℚ),(32408324661/1250000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-98769108354207/80000000000000 : ℚ), (-7/4 : ℚ), (-1365187922347/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (176201336158001/80000000000000 : ℚ), (11/4 : ℚ), (11554107157571/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(77464763072303/4145000000000000 : ℚ), (-1397142076283/25000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(1110771320109/51812500000000 : ℚ), (-2958521733671/6250000000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(-17/80 : ℚ), (-4/7 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(91/352 : ℚ), (-1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(7054936311013/10000000000000 : ℚ),(3527468155507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97513423023/10000000000000 : ℚ),(6094588939/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1601830328709/2000000000000 : ℚ),(4004575821773/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26259334449/500000000000 : ℚ),(525186688981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(141330882099/10000000000000 : ℚ),(1413308821/100000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(121155046509/5000000000000 : ℚ),(242310093019/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-50032679052347/40000000000000 : ℚ), (-17/10 : ℚ), (-9498423919899/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (445135638576069/200000000000000 : ℚ), (27/10 : ℚ), (56762041809951/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1637674977045027/122230000000000000 : ℚ), (-27590800736619/13495000000000000 : ℚ), (-2385594959833/1840820312500 : ℚ)]
            pairSlope := ![(2769632322391/23873046875000 : ℚ), (-200294205497323/843437500000000 : ℚ), (4226415272333/1840820312500 : ℚ)]
            pairLower := ![(-253/2560 : ℚ), (-95/224 : ℚ), (1671/2048 : ℚ)]
            pairUpper := ![(59/176 : ℚ), (-1/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(7357746919461/10000000000000 : ℚ),(3678873459731/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(279365409407/10000000000000 : ℚ),(2182542261/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(8243252566223/10000000000000 : ℚ),(515203285389/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(525574461203/5000000000000 : ℚ),(1051148922407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9663790473/5000000000000 : ℚ),(19327580947/10000000000000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(2886792363833/5000000000000 : ℚ),(5773584727667/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(130724273527/2500000000000 : ℚ),(522897094109/10000000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-102424816175651/80000000000000 : ℚ), (-7/4 : ℚ), (-3660379262341/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (180324027727789/80000000000000 : ℚ), (11/4 : ℚ), (21642745340469/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(48135857950213/3819687500000000 : ℚ), (-13219359494629/6747500000000000 : ℚ), (-1222013297597/920410156250 : ℚ)]
            pairSlope := ![(2628303326407/23873046875000 : ℚ), (-5996450649889/26357421875000 : ℚ), (2142423453847/920410156250 : ℚ)]
            pairLower := ![(-253/2560 : ℚ), (-95/224 : ℚ), (1671/2048 : ℚ)]
            pairUpper := ![(59/176 : ℚ), (-1/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130727830797/5000000000000 : ℚ),(52291132319/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(8196546714899/10000000000000 : ℚ),(81965467149/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(983761151839/10000000000000 : ℚ),(6148507199/62500000000 : ℚ)⟩]
            lowerPowers := ![⟨(17215574837/10000000000000 : ℚ),(8607787419/5000000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(1143030618461/2000000000000 : ℚ),(2857576546153/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(495088906911/10000000000000 : ℚ),(15471528341/312500000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-11273603518033/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (63228009652911/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(17225445929823/785000000000000 : ℚ), (4410722890469/2819000000000000 : ℚ), (-323864784658081/695000000000000 : ℚ)]
          pairSlope := ![(19045314183/49062500000000 : ℚ), (19952025595487/110117187500000 : ℚ), (13923636774087/10859375000000 : ℚ)]
          pairLower := ![(-33/136 : ℚ), (-1/116 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(37/152 : ℚ), (95/256 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165788287029/5000000000000 : ℚ),(331576574059/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(585444533823/5000000000000 : ℚ),(1170889067647/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(218490513353/10000000000000 : ℚ),(109245256677/5000000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(352603769/16000000000 : ℚ),(110188677813/5000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-4358281523593/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (24184763028723/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(8024609399817/392500000000000 : ℚ), (10490589737811/7047500000000000 : ℚ), (-652232081168297/1390000000000000 : ℚ)]
          pairSlope := ![(72293698177/196250000000000 : ℚ), (1186708571119/6882324218750 : ℚ), (13890097411377/10859375000000 : ℚ)]
          pairLower := ![(-33/136 : ℚ), (-1/116 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(37/152 : ℚ), (95/256 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38913227889/1250000000000 : ℚ),(311305823113/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274826852599/2500000000000 : ℚ),(1099307410397/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(101777397367/5000000000000 : ℚ),(40710958947/2000000000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(102672675363/5000000000000 : ℚ),(205345350727/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-23369674134729/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (100056174020109/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(39743362548713/2851250000000000 : ℚ), (-215417981540733/6410000000000000 : ℚ), (-176865408715231/310000000000000 : ℚ)]
          pairSlope := ![(86049238505649/712812500000000 : ℚ), (33504670019521/100156250000000 : ℚ), (1380787195077/968750000000 : ℚ)]
          pairLower := ![(-27/272 : ℚ), (25/232 : ℚ), (25/48 : ℚ)]
          pairUpper := ![(13/38 : ℚ), (29/64 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(343671678451/5000000000000 : ℚ),(687343356903/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1852892111483/10000000000000 : ℚ),(463223027871/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3911795277/2000000000000 : ℚ),(9779488193/5000000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(859125652649/5000000000000 : ℚ),(1718251305299/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-9157310825849/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (38791716174431/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(299377829388541/22810000000000000 : ℚ), (-104212960292913/3205000000000000 : ℚ), (-44664562189381/77500000000000 : ℚ)]
          pairSlope := ![(163470871341457/1425625000000000 : ℚ), (4031454070139/12519531250000 : ℚ), (13812884127921/9687500000000 : ℚ)]
          pairLower := ![(-27/272 : ℚ), (25/232 : ℚ), (25/48 : ℚ)]
          pairUpper := ![(13/38 : ℚ), (29/64 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40880851901/625000000000 : ℚ),(654093630417/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(176325982611/1000000000000 : ℚ),(1763259826111/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17425524753/10000000000000 : ℚ),(8712762377/5000000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(332622494889/2000000000000 : ℚ),(831556237223/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-17050775052117/200000000000000 : ℚ), (-17/10 : ℚ), (-2919353483289/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (82043130636891/200000000000000 : ℚ), (27/10 : ℚ), (5401170722727/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(101484335973897/10210000000000000 : ℚ), (6385371024433/370000000000000 : ℚ), (-8454391652578793/39730000000000000 : ℚ)]
            pairSlope := ![(-50634942963/9970703125000 : ℚ), (39297956711/11562500000000 : ℚ), (7811680882827/9699707031250 : ℚ)]
            pairLower := ![(-3/16 : ℚ), (-7/32 : ℚ), (31/96 : ℚ)]
            pairUpper := ![(493/2816 : ℚ), (47/208 : ℚ), (2647/4096 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(125373345971/2500000000000 : ℚ),(100298676777/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42931668871/5000000000000 : ℚ),(85863337743/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47478663563/312500000000 : ℚ),(1519317234017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125027100063/2500000000000 : ℚ),(500108400253/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(236327493301/5000000000000 : ℚ),(472654986603/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(452531203/50000000000 : ℚ),(90506240601/10000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(3076548614211/10000000000000 : ℚ),(769137153553/2500000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-6642385558281/80000000000000 : ℚ), (-7/4 : ℚ), (-1100710180343/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (31622920933351/80000000000000 : ℚ), (11/4 : ℚ), (80596094623/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(23296378436951/2552500000000000 : ℚ), (2961526038563/185000000000000 : ℚ), (-839704281267611/3973000000000000 : ℚ)]
            pairSlope := ![(-18941214303/3988281250000 : ℚ), (37127324273/11562500000000 : ℚ), (769030621467/969970703125 : ℚ)]
            pairLower := ![(-3/16 : ℚ), (-7/32 : ℚ), (31/96 : ℚ)]
            pairUpper := ![(493/2816 : ℚ), (47/208 : ℚ), (2647/4096 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59307013913/1250000000000 : ℚ),(94891222261/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78622155737/10000000000000 : ℚ),(39311077869/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(143740549697/1000000000000 : ℚ),(1437405496971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114483088953/2500000000000 : ℚ),(457932355813/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(446682324169/10000000000000 : ℚ),(44668232417/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(82954364233/10000000000000 : ℚ),(41477182117/5000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(3010117729059/10000000000000 : ℚ),(150505886453/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-9749257228093/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (57701274308091/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1839742680529/211600000000000 : ℚ), (6385371024433/370000000000000 : ℚ), (-2567775051461027/5570000000000000 : ℚ)]
            pairSlope := ![(4057369845749/41328125000000 : ℚ), (39297956711/11562500000000 : ℚ), (840594101266/679931640625 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (-7/32 : ℚ), (63/128 : ℚ)]
            pairUpper := ![(419/1408 : ℚ), (47/208 : ℚ), (1565/2048 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2240178591/78125000000 : ℚ),(286742859649/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66783882301/625000000000 : ℚ),(1068542116817/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(92179125319/625000000000 : ℚ),(294973201021/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(379097302373/10000000000000 : ℚ),(189548651187/5000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(604655301271/1250000000000 : ℚ),(4837242410169/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-3758856066851/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (4402297311379/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8605532885693/1058000000000000 : ℚ), (2961526038563/185000000000000 : ℚ), (-2583017510609191/5570000000000000 : ℚ)]
            pairSlope := ![(956411436651/10332031250000 : ℚ), (37127324273/11562500000000 : ℚ), (837279259347/679931640625 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (-7/32 : ℚ), (63/128 : ℚ)]
            pairUpper := ![(419/1408 : ℚ), (47/208 : ℚ), (1565/2048 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268489719059/10000000000000 : ℚ),(13424485953/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(500261058111/5000000000000 : ℚ),(1000522116223/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(355876329927/2500000000000 : ℚ),(1423505319709/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(89201317947/2500000000000 : ℚ),(356805271789/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(596577794637/1250000000000 : ℚ),(4772622357097/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-10223813453521/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (2378164133457/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(80295769050837/15245000000000000 : ℚ), (1727470133043/168500000000000 : ℚ), (-2761510111196629/8950000000000000 : ℚ)]
            pairSlope := ![(46733242744331/476406250000000 : ℚ), (6219333952481/52656250000000 : ℚ), (4286745913023/4370117187500 : ℚ)]
            pairLower := ![(-21/416 : ℚ), (-5/64 : ℚ), (77/192 : ℚ)]
            pairUpper := ![(199/704 : ℚ), (17/52 : ℚ), (709/1024 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30070039569/1000000000000 : ℚ),(300700395691/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1101001913637/10000000000000 : ℚ),(550500956819/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3150939779/10000000000000 : ℚ),(157546989/500000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(42421072553/500000000000 : ℚ),(848421451061/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(41244604137/1250000000000 : ℚ),(329956833097/10000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(1853126029871/5000000000000 : ℚ),(3706252059743/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-3945293632487/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (4540022932753/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(18766080077317/3811250000000000 : ℚ), (6497802606543/674000000000000 : ℚ), (-1379467578372901/4475000000000000 : ℚ)]
            pairSlope := ![(10976790711601/119101562500000 : ℚ), (2944951067669/26328125000000 : ℚ), (8484649877703/8740234375000 : ℚ)]
            pairLower := ![(-21/416 : ℚ), (-5/64 : ℚ), (77/192 : ℚ)]
            pairUpper := ![(199/704 : ℚ), (17/52 : ℚ), (709/1024 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(281806688033/10000000000000 : ℚ),(140903344017/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1031823393807/10000000000000 : ℚ),(64488962113/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2713915999/10000000000000 : ℚ),(678479/2500000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(810533772473/10000000000000 : ℚ),(405266886237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(309757012827/10000000000000 : ℚ),(77439253207/2500000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1819375199187/5000000000000 : ℚ),(29110003187/80000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-21220946802249/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (94160776051917/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-322511989707269/31385000000000000 : ℚ), (1727470133043/168500000000000 : ℚ), (-35210560232287/62500000000000 : ℚ)]
            pairSlope := ![(27885056051853/122597656250000 : ℚ), (6219333952481/52656250000000 : ℚ), (84573486933/61035156250 : ℚ)]
            pairLower := ![(77/1664 : ℚ), (-5/64 : ℚ), (141/256 : ℚ)]
            pairUpper := ![(137/352 : ℚ), (17/52 : ℚ), (407/512 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312072747091/5000000000000 : ℚ),(624145494183/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348743615007/2000000000000 : ℚ),(435929518759/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2491213729/10000000000000 : ℚ),(249121373/1000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(782492781613/10000000000000 : ℚ),(391246390807/5000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-8300501909249/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (36440928049383/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-617006878613053/62770000000000000 : ℚ), (6497802606543/674000000000000 : ℚ), (-28431650722551/50000000000000 : ℚ)]
            pairSlope := ![(53217012386967/245195312500000 : ℚ), (2944951067669/26328125000000 : ℚ), (16901247711/12207031250 : ℚ)]
            pairLower := ![(77/1664 : ℚ), (-5/64 : ℚ), (141/256 : ℚ)]
            pairUpper := ![(137/352 : ℚ), (17/52 : ℚ), (407/512 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148223248379/2500000000000 : ℚ),(592892993517/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(828202910213/5000000000000 : ℚ),(1656405820427/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(534094207/2500000000000 : ℚ),(2136376829/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(373215128183/5000000000000 : ℚ),(746430256367/10000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-7158081771967/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (130857058394451/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1420930862833/107880000000000 : ℚ), (4410722890469/2819000000000000 : ℚ), (-2272110642707/2031250000000 : ℚ)]
          pairSlope := ![(210239728546169/842812500000000 : ℚ), (19952025595487/110117187500000 : ℚ), (4303360642707/2031250000000 : ℚ)]
          pairLower := ![(-7/136 : ℚ), (-1/116 : ℚ), (35/48 : ℚ)]
          pairUpper := ![(143/304 : ℚ), (95/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1052659084111/10000000000000 : ℚ),(65791192757/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605819714789/2500000000000 : ℚ),(2423278859157/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3320547181/10000000000000 : ℚ),(1660273591/5000000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1305114531987/10000000000000 : ℚ),(326278632997/2500000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-14135461620459/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (10227047839107/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(11768017404089/930000000000000 : ℚ), (10490589737811/7047500000000000 : ℚ), (-714522307121/625000000000 : ℚ)]
          pairSlope := ![(13966446033323/58125000000000 : ℚ), (1186708571119/6882324218750 : ℚ), (1339522307121/625000000000 : ℚ)]
          pairLower := ![(-7/136 : ℚ), (-1/116 : ℚ), (35/48 : ℚ)]
          pairUpper := ![(143/304 : ℚ), (95/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1009675830031/10000000000000 : ℚ),(63104739377/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1162164527171/5000000000000 : ℚ),(2324329054343/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(286277761/1000000000000 : ℚ),(2862777611/10000000000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1256816136639/10000000000000 : ℚ),(3927550427/31250000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-2134480681207/8000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (168273690898617/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-330475895345533/12135000000000000 : ℚ), (-215417981540733/6410000000000000 : ℚ), (-1698383735659/1437500000000 : ℚ)]
          pairSlope := ![(607824050243101/1516875000000000 : ℚ), (33504670019521/100156250000000 : ℚ), (3135883735659/1437500000000 : ℚ)]
          pairLower := ![(19/272 : ℚ), (25/232 : ℚ), (73/96 : ℚ)]
          pairUpper := ![(41/76 : ℚ), (29/64 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1569471089121/10000000000000 : ℚ),(784735544561/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623235892217/2000000000000 : ℚ),(1558089730543/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3786767891/5000000000000 : ℚ),(7573535783/10000000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(2386763553617/5000000000000 : ℚ),(954705421447/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-21231853002119/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (66244783422323/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-642856770496049/24270000000000000 : ℚ), (-104212960292913/3205000000000000 : ℚ), (-4343347134673/3593750000000 : ℚ)]
          pairSlope := ![(147396167549119/379218750000000 : ℚ), (4031454070139/12519531250000 : ℚ), (7937097134673/3593750000000 : ℚ)]
          pairLower := ![(19/272 : ℚ), (25/232 : ℚ), (73/96 : ℚ)]
          pairUpper := ![(41/76 : ℚ), (29/64 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1516560928721/10000000000000 : ℚ),(758280464361/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752781629799/2500000000000 : ℚ),(3011126519197/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(828739291/1250000000000 : ℚ),(6629914329/10000000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(4708601910217/10000000000000 : ℚ),(2354300955109/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-22371804916493/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (97344491867469/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-41805311950009/5475000000000000 : ℚ), (6385371024433/370000000000000 : ℚ), (-22413957935028993/27110000000000000 : ℚ)]
            pairSlope := ![(2642368508329/10693359375000 : ℚ), (39297956711/11562500000000 : ℚ), (2310196094913/1323730468750 : ℚ)]
            pairLower := ![(1/32 : ℚ), (-7/32 : ℚ), (127/192 : ℚ)]
            pairUpper := ![(1183/2816 : ℚ), (47/208 : ℚ), (3613/4096 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82249282781/1250000000000 : ℚ),(657994262249/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1802675775323/10000000000000 : ℚ),(450668943831/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(409512103347/1250000000000 : ℚ),(3276096826777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(961724443213/10000000000000 : ℚ),(480862221607/5000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(7126423651631/10000000000000 : ℚ),(445401478227/625000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-8759218629333/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (37709912757869/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-80181617546149/10950000000000000 : ℚ), (2961526038563/185000000000000 : ℚ), (-22777995343142999/27110000000000000 : ℚ)]
            pairSlope := ![(10122050779643/42773437500000 : ℚ), (37127324273/11562500000000 : ℚ), (5809148153598/3309326171875 : ℚ)]
            pairLower := ![(1/32 : ℚ), (-7/32 : ℚ), (127/192 : ℚ)]
            pairUpper := ![(1183/2816 : ℚ), (47/208 : ℚ), (3613/4096 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312829236761/5000000000000 : ℚ),(625658473523/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1714086943539/10000000000000 : ℚ),(85704347177/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1604544839263/5000000000000 : ℚ),(3209089678527/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(920912268933/10000000000000 : ℚ),(460456134467/5000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(3540927557129/5000000000000 : ℚ),(7081855114259/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-37682808578199/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (135171809177247/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-432632443906523/8070000000000000 : ℚ), (1727470133043/168500000000000 : ℚ), (-172599185501167/189062500000000 : ℚ)]
            pairSlope := ![(10377051949121/25218750000000 : ℚ), (6219333952481/52656250000000 : ℚ), (10925642798001/5908203125000 : ℚ)]
            pairLower := ![(119/832 : ℚ), (-5/64 : ℚ), (269/384 : ℚ)]
            pairUpper := ![(349/704 : ℚ), (17/52 : ℚ), (919/1024 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1108317899357/10000000000000 : ℚ),(554158949679/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250318165143/1000000000000 : ℚ),(2503181651431/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10487544351/2000000000000 : ℚ),(13109430439/2500000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(3825047654647/10000000000000 : ℚ),(478130956831/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(300754731739/2000000000000 : ℚ),(187971707337/1250000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(3733464293657/5000000000000 : ℚ),(1493385717463/2000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-14897074231967/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (52871745280387/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-842354060068829/16140000000000000 : ℚ), (6497802606543/674000000000000 : ℚ), (-5622503991389517/6050000000000000 : ℚ)]
            pairSlope := ![(100410963348553/252187500000000 : ℚ), (2944951067669/26328125000000 : ℚ), (11007209317293/5908203125000 : ℚ)]
            pairLower := ![(119/832 : ℚ), (-5/64 : ℚ), (269/384 : ℚ)]
            pairUpper := ![(349/704 : ℚ), (17/52 : ℚ), (919/1024 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1064076730853/10000000000000 : ℚ),(532038365427/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(600815287277/2500000000000 : ℚ),(2403261149109/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1486842677/312500000000 : ℚ),(9515793133/2000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1878788561059/5000000000000 : ℚ),(3757577122119/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(725964051703/5000000000000 : ℚ),(1451928103407/10000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(7426646894549/10000000000000 : ℚ),(148532937891/200000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (5/16 : ℚ)
        (.split 2 (-7/16 : ℚ)
          (.cell
            { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-1988617964743/8000000000000 : ℚ)]
              slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (160938836763543/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-9361206969739/98750000000000 : ℚ), (6340437631297/466500000000000 : ℚ), (-3369515908783/2539062500000 : ℚ)]
              pairSlope := ![(3261242053509/6171875000000 : ℚ), (11443165348901/583125000000000 : ℚ), (5908578408783/2539062500000 : ℚ)]
              pairLower := ![(145/704 : ℚ), (-2/11 : ℚ), (319/384 : ℚ)]
              pairUpper := ![(191/352 : ℚ), (47/208 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1462219091721/10000000000000 : ℚ),(731109545861/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1490174414477/5000000000000 : ℚ),(596069765791/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(140361314361/10000000000000 : ℚ),(70180657181/5000000000000 : ℚ)⟩, ⟨(20047062023/2000000000000 : ℚ),(25058827529/2500000000000 : ℚ)⟩, ⟨(6060947727477/10000000000000 : ℚ),(3030473863739/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(76768824651/400000000000 : ℚ),(479805154069/2500000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-19755032719349/80000000000000 : ℚ)]
              slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (63274255900097/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-73454653947159/790000000000000 : ℚ), (781334630291/62200000000000 : ℚ), (-3453427136827/2539062500000 : ℚ)]
              pairSlope := ![(198428830017/385742187500 : ℚ), (574231801/31100000000 : ℚ), (5992489636827/2539062500000 : ℚ)]
              pairLower := ![(145/704 : ℚ), (-2/11 : ℚ), (319/384 : ℚ)]
              pairUpper := ![(191/352 : ℚ), (47/208 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(705536882833/5000000000000 : ℚ),(1411073765667/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2876102540913/10000000000000 : ℚ),(1438051270457/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(64849584499/5000000000000 : ℚ),(129699168999/10000000000000 : ℚ)⟩, ⟨(92045509049/10000000000000 : ℚ),(1840910181/200000000000 : ℚ)⟩, ⟨(6005006908781/10000000000000 : ℚ),(3002503454391/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(186144168551/1000000000000 : ℚ),(1861441685511/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-68678733280999/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (197250156495171/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-124046043335219/715000000000000 : ℚ), (6574483209463/1065000000000000 : ℚ), (-768442030399/561523437500 : ℚ)]
              pairSlope := ![(4509292973/6347656250 : ℚ), (278153259527/2130000000000 : ℚ), (1329965467899/561523437500 : ℚ)]
              pairLower := ![(419/1408 : ℚ), (-1/22 : ℚ), (653/768 : ℚ)]
              pairUpper := ![(53/88 : ℚ), (17/52 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2019962743557/10000000000000 : ℚ),(1009981371779/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(913195168959/2500000000000 : ℚ),(3652780675837/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(379097302373/10000000000000 : ℚ),(189548651187/5000000000000 : ℚ)⟩, ⟨(2373880001/10000000000000 : ℚ),(1186940001/5000000000000 : ℚ)⟩, ⟨(1290685083787/2000000000000 : ℚ),(806678177367/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-27454110867481/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (15603149197493/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-184125087365201/1072500000000000 : ℚ), (516443844581/88750000000000 : ℚ), (-137041852619/97656250000 : ℚ)]
              pairSlope := ![(424615661603/609375000000 : ℚ), (21929276523297/177500000000000 : ℚ), (234698102619/97656250000 : ℚ)]
              pairLower := ![(419/1408 : ℚ), (-1/22 : ℚ), (653/768 : ℚ)]
              pairUpper := ![(53/88 : ℚ), (17/52 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(478761699/2441406250 : ℚ),(392201583821/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3546170272157/10000000000000 : ℚ),(1773085136079/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(89201317947/2500000000000 : ℚ),(356805271789/10000000000000 : ℚ)⟩, ⟨(2033937613/10000000000000 : ℚ),(1016968807/5000000000000 : ℚ)⟩, ⟨(6401295759841/10000000000000 : ℚ),(3200647879921/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 2 (-7/16 : ℚ)
          (.cell
            { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-35419056717173/200000000000000 : ℚ)]
              slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (130000535010027/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-2448748322189/49375000000000 : ℚ), (76597103450869/6730000000000000 : ℚ), (-37858134749129/28437500000000 : ℚ)]
              pairSlope := ![(4793027274717/12343750000000 : ℚ), (-986972353433/42062500000000 : ℚ), (66295634749129/28437500000000 : ℚ)]
              pairLower := ![(9/64 : ℚ), (-7/32 : ℚ), (453/544 : ℚ)]
              pairUpper := ![(21/44 : ℚ), (9/55 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260434240567/2500000000000 : ℚ),(1041736962269/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(481483463/2000000000 : ℚ),(2407417315001/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3050128389731/5000000000000 : ℚ),(6100256779463/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1357281311391/10000000000000 : ℚ),(42415040981/312500000000 : ℚ)⟩, ⟨(18854521821/2500000000000 : ℚ),(15083617457/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-13986094044843/80000000000000 : ℚ)]
              slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (50790723037549/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-7615577121687/158000000000000 : ℚ), (282417130943/26920000000000 : ℚ), (-19401497597919/14218750000000 : ℚ)]
              pairSlope := ![(462949385613/1234375000000 : ℚ), (-925829159871/42062500000000 : ℚ), (33620247597919/14218750000000 : ℚ)]
              pairLower := ![(9/64 : ℚ), (-7/32 : ℚ), (453/544 : ℚ)]
              pairUpper := ![(21/44 : ℚ), (9/55 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(999006717487/10000000000000 : ℚ),(62437919843/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2308669228979/10000000000000 : ℚ),(115433461449/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1208935350637/2000000000000 : ℚ),(3022338376593/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(654000686977/5000000000000 : ℚ),(261600274791/2000000000000 : ℚ)⟩, ⟨(68892112933/10000000000000 : ℚ),(34446056467/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-52942621448021/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (33487953214203/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-214348807203237/1865000000000000 : ℚ), (1844230272597/247000000000000 : ℚ), (-34520718743139/25156250000000 : ℚ)]
              pairSlope := ![(24808686986369/43710937500000 : ℚ), (3182332933373/38593750000000 : ℚ), (59676968743139/25156250000000 : ℚ)]
              pairLower := ![(399/1664 : ℚ), (-5/64 : ℚ), (927/1088 : ℚ)]
              pairUpper := ![(6/11 : ℚ), (3/11 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77856796247/500000000000 : ℚ),(1557135924941/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550368204361/5000000000000 : ℚ),(3100736408723/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(211598628807/10000000000000 : ℚ),(26449828601/1250000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1622397518483/2500000000000 : ℚ),(6489590073933/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩, ⟨(299548492157/10000000000000 : ℚ),(149774246079/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-21061904729331/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (65906858834949/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1053502970563463/9325000000000000 : ℚ), (3434120221391/494000000000000 : ℚ), (-252861170123/179687500000 : ℚ)]
              pairSlope := ![(20155235454783/36425781250000 : ℚ), (747141764259/9648437500000 : ℚ), (432548670123/179687500000 : ℚ)]
              pairLower := ![(399/1664 : ℚ), (-5/64 : ℚ), (927/1088 : ℚ)]
              pairUpper := ![(6/11 : ℚ), (3/11 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1504421766379/10000000000000 : ℚ),(75221088319/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2995766310679/10000000000000 : ℚ),(74894157767/250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(197017057173/10000000000000 : ℚ),(98508528587/5000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(6437834481339/10000000000000 : ℚ),(321891724067/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩, ⟨(2807072091/100000000000 : ℚ),(280707209101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-761028614107/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (6381876481659/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(570895825542637/33850000000000000 : ℚ), (693865353357/77500000000000 : ℚ), (-863143670510573/1810000000000000 : ℚ)]
          pairSlope := ![(-42975830135979/528906250000000 : ℚ), (304382932341/6054687500000 : ℚ), (1144898231613/883789062500 : ℚ)]
          pairLower := ![(-89/288 : ℚ), (-15/128 : ℚ), (239/512 : ℚ)]
          pairUpper := ![(119/832 : ℚ), (65/272 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111915972661/10000000000000 : ℚ),(55957986331/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(295457244521/5000000000000 : ℚ),(590914489043/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(209876254621/5000000000000 : ℚ),(419752509243/10000000000000 : ℚ)⟩, ⟨(30618187721/10000000000000 : ℚ),(15309093861/5000000000000 : ℚ)⟩, ⟨(639168615777/5000000000000 : ℚ),(255667446311/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10487544351/2000000000000 : ℚ),(13109430439/2500000000000 : ℚ)⟩, ⟨(209666971451/10000000000000 : ℚ),(52416742863/2500000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1441745089579/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (11962327589421/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(534016497881489/33850000000000000 : ℚ), (12815051825753/1550000000000000 : ℚ), (-13584599032067/28281250000000 : ℚ)]
          pairSlope := ![(-5092964378541/66113281250000 : ℚ), (1425276673423/30273437500000 : ℚ), (1142411303533/883789062500 : ℚ)]
          pairLower := ![(-89/288 : ℚ), (-15/128 : ℚ), (239/512 : ℚ)]
          pairUpper := ![(119/832 : ℚ), (65/272 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102981792111/10000000000000 : ℚ),(6436362007/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108748432631/2000000000000 : ℚ),(135935540789/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(49476980781/1250000000000 : ℚ),(395815846249/10000000000000 : ℚ)⟩, ⟨(6876438363/2500000000000 : ℚ),(27505753453/10000000000000 : ℚ)⟩, ⟨(1230557282459/10000000000000 : ℚ),(61527864123/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1486842677/312500000000 : ℚ),(9515793133/2000000000000 : ℚ)⟩, ⟨(19518536209/1000000000000 : ℚ),(195185362091/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-11871118905829/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (13063555820763/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(53228716013111/3863750000000000 : ℚ), (-27228851586451/14210000000000000 : ℚ), (-1876698162887861/3230000000000000 : ℚ)]
          pairSlope := ![(10573171995321/241484375000000 : ℚ), (2276305195659/13876953125000 : ℚ), (4535116760647/3154296875000 : ℚ)]
          pairLower := ![(-91/576 : ℚ), (3/256 : ℚ), (541/1024 : ℚ)]
          pairUpper := ![(53/208 : ℚ), (23/68 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87287639013/2500000000000 : ℚ),(349150556053/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604794250961/5000000000000 : ℚ),(1209588501923/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(68591619029/10000000000000 : ℚ),(6859161903/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1785758528241/10000000000000 : ℚ),(892879264121/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(49865920371/2000000000000 : ℚ),(3895775029/156250000000 : ℚ)⟩, ⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-4593667196787/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (25008007164811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(197402606266197/15455000000000000 : ℚ), (-64513735267/35525000000000 : ℚ), (-1896217453685957/3230000000000000 : ℚ)]
          pairSlope := ![(99630213579/2414843750000 : ℚ), (2156249946703/13876953125000 : ℚ), (4537719877359/3154296875000 : ℚ)]
          pairLower := ![(-91/576 : ℚ), (3/256 : ℚ), (541/1024 : ℚ)]
          pairUpper := ![(53/208 : ℚ), (23/68 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328119085483/10000000000000 : ℚ),(82029771371/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(710454749/6250000000 : ℚ),(1136727598401/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(62546354133/10000000000000 : ℚ),(31273177067/5000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1729687306393/10000000000000 : ℚ),(864843653197/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(232854411533/10000000000000 : ℚ),(116427205767/5000000000000 : ℚ)⟩, ⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-17050775052117/200000000000000 : ℚ), (-17/10 : ℚ), (-609027113637/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (82043130636891/200000000000000 : ℚ), (27/10 : ℚ), (10067009223231/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(404569091367857/49670000000000000 : ℚ), (131055091867513/12490000000000000 : ℚ), (-1295324115262369/5620000000000000 : ℚ)]
            pairSlope := ![(-673722044237/9701171875000 : ℚ), (-58326715795187/780625000000000 : ℚ), (18393646676391/21953125000000 : ℚ)]
            pairLower := ![(-83/320 : ℚ), (-31/112 : ℚ), (87/256 : ℚ)]
            pairUpper := ![(263/2816 : ℚ), (25/232 : ℚ), (1171/1792 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(125373345971/2500000000000 : ℚ),(100298676777/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4478140541/2500000000000 : ℚ),(3582512433/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47478663563/312500000000 : ℚ),(1519317234017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93213048363/5000000000000 : ℚ),(186426096727/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(130790413339/5000000000000 : ℚ),(261580826679/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1659099241/1000000000000 : ℚ),(16590992411/10000000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(198139480351/625000000000 : ℚ),(3170231685617/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-6642385558281/80000000000000 : ℚ), (-7/4 : ℚ), (-223058253023/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (31622920933351/80000000000000 : ℚ), (11/4 : ℚ), (3648059706863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(93837959210893/12417500000000000 : ℚ), (60977170999393/6245000000000000 : ℚ), (-161007779632107/702500000000000 : ℚ)]
            pairSlope := ![(-126377295099/1940234375000 : ℚ), (-27456267070029/390312500000000 : ℚ), (9063027412411/10976562500000 : ℚ)]
            pairLower := ![(-83/320 : ℚ), (-31/112 : ℚ), (87/256 : ℚ)]
            pairUpper := ![(263/2816 : ℚ), (25/232 : ℚ), (1171/1792 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59307013913/1250000000000 : ℚ),(94891222261/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15932732357/10000000000000 : ℚ),(7966366179/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(143740549697/1000000000000 : ℚ),(1437405496971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82910447883/5000000000000 : ℚ),(165820895767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48902640479/2000000000000 : ℚ),(61128300599/2500000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2947260443/2000000000000 : ℚ),(1842037777/1250000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(1551750704177/5000000000000 : ℚ),(620700281671/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-3284313098441/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (5816991306663/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(106456920807463/10350000000000000 : ℚ), (131055091867513/12490000000000000 : ℚ), (-363886971061031/757200000000000 : ℚ)]
            pairSlope := ![(263871474053/20214843750000 : ℚ), (-58326715795187/780625000000000 : ℚ), (23380699368593/18486328125000 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (-31/112 : ℚ), (517/1024 : ℚ)]
            pairUpper := ![(281/1408 : ℚ), (25/232 : ℚ), (689/896 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9659744407/1000000000000 : ℚ),(96597444071/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134652576543/2500000000000 : ℚ),(538610306173/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(1579845376141/10000000000000 : ℚ),(789922688071/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16113500941/1250000000000 : ℚ),(128908007529/10000000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(245997264297/500000000000 : ℚ),(4919945285941/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-1241018397637/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (10873813722299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(434911610273/46000000000000 : ℚ), (60977170999393/6245000000000000 : ℚ), (-1526228964536139/3155000000000000 : ℚ)]
            pairSlope := ![(2195271243/179687500000 : ℚ), (-27456267070029/390312500000000 : ℚ), (1553520656513/1232421875000 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (-31/112 : ℚ), (517/1024 : ℚ)]
            pairUpper := ![(281/1408 : ℚ), (25/232 : ℚ), (689/896 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44322085629/5000000000000 : ℚ),(88644171259/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61783032513/1250000000000 : ℚ),(98852852021/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(381692935029/2500000000000 : ℚ),(1526771740117/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14866032983/1250000000000 : ℚ),(23785652773/2000000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(4855744575501/10000000000000 : ℚ),(2427872287751/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-4822602949337/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (37043661695211/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(16371357904669/2293000000000000 : ℚ), (51663950381593/5742500000000000 : ℚ), (-3316877511935841/10130000000000000 : ℚ)]
            pairSlope := ![(269718220937/7165625000000 : ℚ), (27666428948193/717812500000000 : ℚ), (20026970946367/19785156250000 : ℚ)]
            pairLower := ![(-73/640 : ℚ), (-29/224 : ℚ), (213/512 : ℚ)]
            pairUpper := ![(149/704 : ℚ), (13/58 : ℚ), (313/448 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70920631607/5000000000000 : ℚ),(28368252643/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85749216887/1250000000000 : ℚ),(685993735097/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3557916943/1250000000000 : ℚ),(5692667109/2000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(936690325409/10000000000000 : ℚ),(93669032541/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(151062526879/10000000000000 : ℚ),(944140793/62500000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(379768617489/1000000000000 : ℚ),(3797686174891/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-1835290210583/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (13948161021641/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6011565713771/917200000000000 : ℚ), (2973458004519/358906250000000 : ℚ), (-3316889362447019/10130000000000000 : ℚ)]
            pairSlope := ![(314165869941/8957031250000 : ℚ), (25877452837187/717812500000000 : ℚ), (2479487335451/2473144531250 : ℚ)]
            pairLower := ![(-73/640 : ℚ), (-29/224 : ℚ), (213/512 : ℚ)]
            pairUpper := ![(149/704 : ℚ), (13/58 : ℚ), (313/448 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131092157897/10000000000000 : ℚ),(65546078949/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126801463833/2000000000000 : ℚ),(317003659583/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2553541597/1000000000000 : ℚ),(25535415971/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(112062815543/1250000000000 : ℚ),(179300504869/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(69888775247/5000000000000 : ℚ),(27955510099/2000000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(116568823009/312500000000 : ℚ),(3730202336289/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-10917171899263/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (2478474908757/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(7681853796383/1899000000000000 : ℚ), (51663950381593/5742500000000000 : ℚ), (-9900636920651039/16995000000000000 : ℚ)]
            pairSlope := ![(881033735021/7417968750000 : ℚ), (27666428948193/717812500000000 : ℚ), (23434978328321/16596679687500 : ℚ)]
            pairLower := ![(-17/512 : ℚ), (-29/224 : ℚ), (1151/2048 : ℚ)]
            pairUpper := ![(107/352 : ℚ), (13/58 : ℚ), (179/224 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(321093291153/10000000000000 : ℚ),(160546645577/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147442087387/10000000000000 : ℚ),(286860521847/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(508338727/5000000000000 : ℚ),(203335491/2000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(1055072994203/5000000000000 : ℚ),(2110145988407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(401486557009/10000000000000 : ℚ),(40148655701/1000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(5458000035309/10000000000000 : ℚ),(545800003531/1000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-4217977804527/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (23686368367541/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(72206375567239/18990000000000000 : ℚ), (2973458004519/358906250000000 : ℚ), (-6665828116725119/11330000000000000 : ℚ)]
            pairSlope := ![(103791107387/927246093750 : ℚ), (25877452837187/717812500000000 : ℚ), (3904745291671/2766113281250 : ℚ)]
            pairLower := ![(-17/512 : ℚ), (-29/224 : ℚ), (1151/2048 : ℚ)]
            pairUpper := ![(107/352 : ℚ), (13/58 : ℚ), (179/224 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301284128893/10000000000000 : ℚ),(150642064447/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215330621523/2000000000000 : ℚ),(33645409613/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(42875791/500000000000 : ℚ),(857515821/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(205021672083/1000000000000 : ℚ),(2050216720831/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(756559449/20000000000 : ℚ),(378279724501/10000000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(1349285314137/2500000000000 : ℚ),(5397141256549/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-15875935453659/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (78436947320379/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(250252733516377/12170000000000000 : ℚ), (693865353357/77500000000000 : ℚ), (-600936345517/533203125000 : ℚ)]
          pairSlope := ![(729589369041/7606250000000 : ℚ), (304382932341/6054687500000 : ℚ), (1134139470517/533203125000 : ℚ)]
          pairLower := ![(-29/192 : ℚ), (-15/128 : ℚ), (751/1024 : ℚ)]
          pairUpper := ![(35/104 : ℚ), (65/272 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(466939278047/10000000000000 : ℚ),(14591852439/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90783503843/625000000000 : ℚ),(1452536061489/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12150419501/2000000000000 : ℚ),(30376048753/5000000000000 : ℚ)⟩, ⟨(30618187721/10000000000000 : ℚ),(15309093861/5000000000000 : ℚ)⟩, ⟨(2164651323707/5000000000000 : ℚ),(865860529483/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6605469881/125000000000 : ℚ),(528437590481/10000000000000 : ℚ)⟩, ⟨(209666971451/10000000000000 : ℚ),(52416742863/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-6176537995863/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (30193000783407/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(235092672144079/12170000000000000 : ℚ), (12815051825753/1550000000000000 : ℚ), (-438754662493/380859375000 : ℚ)]
          pairSlope := ![(1736120217429/19015625000000 : ℚ), (1425276673423/30273437500000 : ℚ), (819614037493/380859375000 : ℚ)]
          pairLower := ![(-29/192 : ℚ), (-15/128 : ℚ), (751/1024 : ℚ)]
          pairUpper := ![(35/104 : ℚ), (65/272 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441181285417/10000000000000 : ℚ),(220590642709/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(686204563259/5000000000000 : ℚ),(1372409126519/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1727293493/312500000000 : ℚ),(55273391777/10000000000000 : ℚ)⟩, ⟨(6876438363/2500000000000 : ℚ),(27505753453/10000000000000 : ℚ)⟩, ⟨(1065675434387/2500000000000 : ℚ),(4262701737549/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(250216210943/5000000000000 : ℚ),(500432421887/10000000000000 : ℚ)⟩, ⟨(19518536209/1000000000000 : ℚ),(195185362091/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-5906580564777/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (4637756323953/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2800848886223/688437500000000 : ℚ), (-27228851586451/14210000000000000 : ℚ), (-121928658797/102539062500 : ℚ)]
          pairSlope := ![(477768583851/2151367187500 : ℚ), (2276305195659/13876953125000 : ℚ), (224467721297/102539062500 : ℚ)]
          pairLower := ![(-7/384 : ℚ), (3/256 : ℚ), (1565/2048 : ℚ)]
          pairUpper := ![(11/26 : ℚ), (23/68 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108576848617/1250000000000 : ℚ),(868614788937/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2147109409237/10000000000000 : ℚ),(1073554704619/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(201405071/10000000000000 : ℚ),(12587817/625000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(604655301271/1250000000000 : ℚ),(4837242410169/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(980239525791/10000000000000 : ℚ),(30632485181/312500000000 : ℚ)⟩, ⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-11622616477847/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (9029329545027/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(85794736406417/22030000000000000 : ℚ), (-64513735267/35525000000000 : ℚ), (-956326401801/786132812500 : ℚ)]
          pairSlope := ![(18306761851131/86054687500000 : ℚ), (2156249946703/13876953125000 : ℚ), (1742459214301/786132812500 : ℚ)]
          pairLower := ![(-7/384 : ℚ), (3/256 : ℚ), (1565/2048 : ℚ)]
          pairUpper := ![(11/26 : ℚ), (23/68 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(830186891273/10000000000000 : ℚ),(415093445637/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1026060175571/5000000000000 : ℚ),(2052120351143/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20607189/1250000000000 : ℚ),(164857513/10000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(596577794637/1250000000000 : ℚ),(4772622357097/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(93897315757/1000000000000 : ℚ),(938973157571/10000000000000 : ℚ)⟩, ⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-9196187265999/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (55618036545933/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17193842296929/1922500000000000 : ℚ), (131055091867513/12490000000000000 : ℚ), (-3244477335679307/3845000000000000 : ℚ)]
            pairSlope := ![(2189815596287/21027343750000 : ℚ), (-58326715795187/780625000000000 : ℚ), (26519702802299/15019531250000 : ℚ)]
            pairLower := ![(-49/640 : ℚ), (-31/112 : ℚ), (343/512 : ℚ)]
            pairUpper := ![(861/2816 : ℚ), (25/232 : ℚ), (1585/1792 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270476096057/10000000000000 : ℚ),(135238048029/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1029963639739/10000000000000 : ℚ),(51498181987/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9701602719/10000000000000 : ℚ),(60635017/62500000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(1695255780123/5000000000000 : ℚ),(3390511560247/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(407849892953/10000000000000 : ℚ),(203924946477/5000000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(7179040532003/10000000000000 : ℚ),(1794760133001/2500000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-3541785656903/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (21193853301511/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(64442724199057/7690000000000000 : ℚ), (60977170999393/6245000000000000 : ℚ), (-6596625208810651/7690000000000000 : ℚ)]
            pairSlope := ![(295314873623/3003906250000 : ℚ), (-27456267070029/390312500000000 : ℚ), (26682870575137/15019531250000 : ℚ)]
            pairLower := ![(-49/640 : ℚ), (-31/112 : ℚ), (343/512 : ℚ)]
            pairUpper := ![(861/2816 : ℚ), (25/232 : ℚ), (1585/1792 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252984689777/10000000000000 : ℚ),(126492344889/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3853427873/40000000000 : ℚ),(963356968251/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(426593561/500000000000 : ℚ),(8531871221/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(3323276200859/10000000000000 : ℚ),(166163810043/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(192193582461/5000000000000 : ℚ),(384387164923/10000000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(142702297089/200000000000 : ℚ),(7135114854451/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-19343756518969/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (88826764852899/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47487983168419/13977500000000000 : ℚ), (131055091867513/12490000000000000 : ℚ), (-84805326397/63476562500 : ℚ)]
            pairSlope := ![(501575170613/2183984375000 : ℚ), (-58326715795187/780625000000000 : ℚ), (148281888897/63476562500 : ℚ)]
            pairLower := ![(19/1280 : ℚ), (-31/112 : ℚ), (855/1024 : ℚ)]
            pairUpper := ![(145/352 : ℚ), (25/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(284467007631/5000000000000 : ℚ),(568934015263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(411235022467/2500000000000 : ℚ),(1644940089869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(115655903/10000000000000 : ℚ),(3614247/312500000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(6144670888677/10000000000000 : ℚ),(3072335444339/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(912070511563/10000000000000 : ℚ),(228017627891/2500000000000 : ℚ)⟩, ⟨(12206480693/5000000000000 : ℚ),(24412961387/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-7553278993873/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (34317714490147/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-181810816050411/55910000000000000 : ℚ), (60977170999393/6245000000000000 : ℚ), (-2260105169427/1650390625000 : ℚ)]
            pairSlope := ![(4798281559577/21839843750000 : ℚ), (-27456267070029/390312500000000 : ℚ), (3910495794427/1650390625000 : ℚ)]
            pairLower := ![(19/1280 : ℚ), (-31/112 : ℚ), (855/1024 : ℚ)]
            pairUpper := ![(145/352 : ℚ), (25/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134879982033/2500000000000 : ℚ),(539519928133/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(389974028297/2500000000000 : ℚ),(1559896113189/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23425291/2500000000000 : ℚ),(18740233/2000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(1522376051393/2500000000000 : ℚ),(6089504205573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(436254265089/5000000000000 : ℚ),(872508530179/10000000000000 : ℚ)⟩, ⟨(21839518813/10000000000000 : ℚ),(10919759407/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-20423947834917/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (91918387336131/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-536274264659919/49090000000000000 : ℚ), (51663950381593/5742500000000000 : ℚ), (-510063810686911/549200000000000 : ℚ)]
            pairSlope := ![(9008444903997/38351562500000 : ℚ), (27666428948193/717812500000000 : ℚ), (6260798679051/3352050781250 : ℚ)]
            pairLower := ![(61/1280 : ℚ), (-29/224 : ℚ), (725/1024 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (13/58 : ℚ), (403/448 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150176087021/2500000000000 : ℚ),(120140869617/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(425548089519/2500000000000 : ℚ),(1702192358077/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2697265121/10000000000000 : ℚ),(1348632561/5000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(492053978703/1250000000000 : ℚ),(31491454637/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(1878507768699/2500000000000 : ℚ),(7514031074797/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-7983097218317/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (7109579581423/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-32091624554831/3068125000000000 : ℚ), (2973458004519/358906250000000 : ℚ), (-12984754183653397/13730000000000000 : ℚ)]
            pairSlope := ![(8603895431813/38351562500000 : ℚ), (25877452837187/717812500000000 : ℚ), (3154648869603/1676025390625 : ℚ)]
            pairLower := ![(61/1280 : ℚ), (-29/224 : ℚ), (725/1024 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (13/58 : ℚ), (403/448 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(285110614939/5000000000000 : ℚ),(570221229879/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100988346327/625000000000 : ℚ),(1615813541233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(579121433/2500000000000 : ℚ),(2316485733/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(386905262931/1000000000000 : ℚ),(3869052629311/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(3737182811571/5000000000000 : ℚ),(7474365623143/10000000000000 : ℚ)⟩] }
        )
        (.split 0 (7/16 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-39693789299603/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (139669867209897/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-11965665302160461/169735000000000000 : ℚ), (17987779757187/2487500000000000 : ℚ), (-3091710049/2246093750 : ℚ)]
              pairSlope := ![(1167618690845101/2652109375000000 : ℚ), (14433578489291/310937500000000 : ℚ), (5337803799/2246093750 : ℚ)]
              pairLower := ![(1855/10112 : ℚ), (-11/104 : ℚ), (1749/2048 : ℚ)]
              pairUpper := ![(43/88 : ℚ), (13/58 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1167464391163/10000000000000 : ℚ),(291866097791/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517295804481/2000000000000 : ℚ),(1293239511203/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(12834487051/1250000000000 : ℚ),(102675896409/10000000000000 : ℚ)⟩, ⟨(23215082631/10000000000000 : ℚ),(2901885329/1250000000000 : ℚ)⟩, ⟨(6530427530649/10000000000000 : ℚ),(130608550613/200000000000 : ℚ)⟩]
              upperPowers := ![⟨(1446310753537/10000000000000 : ℚ),(723155376769/5000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-15707186950179/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (54683760856461/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-11673491235819913/169735000000000000 : ℚ), (16557632948619/2487500000000000 : ℚ), (-515235048231/364990234375 : ℚ)]
              pairSlope := ![(1130664985013509/2652109375000000 : ℚ), (53874012850073/1243750000000000 : ℚ), (880225282606/364990234375 : ℚ)]
              pairLower := ![(1855/10112 : ℚ), (-11/104 : ℚ), (1749/2048 : ℚ)]
              pairUpper := ![(43/88 : ℚ), (13/58 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1121941925011/10000000000000 : ℚ),(280485481253/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99425019739/400000000000 : ℚ),(621406373369/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(11791087407/1250000000000 : ℚ),(94328699257/10000000000000 : ℚ)⟩, ⟨(2074857147/1000000000000 : ℚ),(20748571471/10000000000000 : ℚ)⟩, ⟨(259163954783/400000000000 : ℚ),(809887358697/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(1395439153817/10000000000000 : ℚ),(697719576909/5000000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-28753177038529/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (114006982494537/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-3271220738794831/85410000000000000 : ℚ), (45358091101351/7055000000000000 : ℚ), (-1985594857549/1437500000000 : ℚ)]
              pairSlope := ![(5481335239699/16681640625000 : ℚ), (8250172610337/440937500000000 : ℚ), (3423094857549/1437500000000 : ℚ)]
              pairLower := ![(329/2560 : ℚ), (-29/224 : ℚ), (137/160 : ℚ)]
              pairUpper := ![(19/44 : ℚ), (11/61 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422840838801/5000000000000 : ℚ),(845681677603/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422248083313/2000000000000 : ℚ),(1055620208283/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3928086277/1000000000000 : ℚ),(39280862771/10000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(131538102849/200000000000 : ℚ),(6576905142451/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(784259309/80000000000 : ℚ),(49016206813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-2262030280039/16000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (44370450024527/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-60839312892193/1642500000000000 : ℚ), (248320462113253/42330000000000000 : ℚ), (-509107952437/359375000000 : ℚ)]
              pairSlope := ![(405240996919/1283203125000 : ℚ), (91907886077/5291250000000 : ℚ), (868482952437/359375000000 : ℚ)]
              pairLower := ![(329/2560 : ℚ), (-29/224 : ℚ), (137/160 : ℚ)]
              pairUpper := ![(19/44 : ℚ), (11/61 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161573591431/2000000000000 : ℚ),(201966989289/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1008419318739/5000000000000 : ℚ),(2016838637479/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(35451026489/10000000000000 : ℚ),(3545102649/1000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(6526068190251/10000000000000 : ℚ),(1631517047563/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(4499278147/500000000000 : ℚ),(89985562941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/4,1/2,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,1/2,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart005
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![1/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart003.checkedPacket, HlawkaHalfFarEta12CoverPart005.checkedPacket⟩

#print axioms solution
