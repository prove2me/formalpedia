-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_023
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:00:01.05231+00:00
-- url     : https://prove2.me/submissions/c96509a8-27c5-4f61-921d-9207307a7a9d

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
namespace HlawkaHalfFarEta12CoverPart033
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ)) 2 (1/8 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (5/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (5/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-14466708979509/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (73978036403859/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(7677845771907/905000000000000 : ℚ), (-52758014458001/686000000000000 : ℚ), (-166291106571419/265000000000000 : ℚ)]
          pairSlope := ![(-26865886331/441894531250 : ℚ), (47148719982583/107187500000000 : ℚ), (12607386967903/8281250000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (17/82 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(53/512 : ℚ), (15/32 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106372860143/2500000000000 : ℚ),(425491440573/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(342490909277/2500000000000 : ℚ),(1369963637109/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(21903622869/10000000000000 : ℚ),(2190362287/1000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(3607893711937/5000000000000 : ℚ),(57726299391/80000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-5618597907087/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (5685528040071/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(14214544640949/1810000000000000 : ℚ), (-128682363488827/1715000000000000 : ℚ), (-1009802587446941/1590000000000000 : ℚ)]
          pairSlope := ![(-201415489609/3535156250000 : ℚ), (45621350405017/107187500000000 : ℚ), (7582571641519/4968750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (17/82 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(53/512 : ℚ), (15/32 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(401328421933/10000000000000 : ℚ),(200664210967/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323041365913/2500000000000 : ℚ),(1292165463653/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19555379511/10000000000000 : ℚ),(2444422439/1250000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1434463000231/2000000000000 : ℚ),(1793078750289/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-33180716415007/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (124765457624703/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4663985107917/830000000000000 : ℚ), (-273363142441333/1550000000000000 : ℚ), (-296168914435333/390000000000000 : ℚ)]
          pairSlope := ![(16400188191/202636718750 : ℚ), (66800397760027/96875000000000 : ℚ), (1282636834673/761718750000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (107/328 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(67/256 : ℚ), (9/16 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(975903423969/10000000000000 : ℚ),(97590342397/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1155235718747/5000000000000 : ℚ),(462094287499/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(134005944871/5000000000000 : ℚ),(268011889743/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-13086399953239/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (48686504694421/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4337346155183/830000000000000 : ℚ), (-135145967147419/775000000000000 : ℚ), (-60130064950231/78000000000000 : ℚ)]
          pairSlope := ![(4915090897/64843750000 : ℚ), (16356537788993/24218750000000 : ℚ), (2578262772461/1523437500000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (107/328 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(67/256 : ℚ), (9/16 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(934742853801/10000000000000 : ℚ),(467371426901/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(442604588131/2000000000000 : ℚ),(138313933791/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5012747147/200000000000 : ℚ),(250637357351/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 1 (1/8 : ℚ)
        (.split 0 (9/16 : ℚ)
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-135339247757877/200000000000000 : ℚ), (-17/10 : ℚ), (-34389451681609/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (60469610892183/40000000000000 : ℚ), (27/10 : ℚ), (127608172415001/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(876798095827/103750000000000 : ℚ), (-226270606755077/1934000000000000 : ℚ), (-31273786833357/24218750000000 : ℚ)]
              pairSlope := ![(99732921609/2593750000000 : ℚ), (158767983290163/302187500000000 : ℚ), (55492536833357/24218750000000 : ℚ)]
              pairLower := ![(-1/8 : ℚ), (49/169 : ℚ), (677/832 : ℚ)]
              pairUpper := ![(53/240 : ℚ), (15/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(505727230611/5000000000000 : ℚ),(1011454461223/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(1399759511393/2500000000000 : ℚ),(5599038045573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2363114303981/10000000000000 : ℚ),(1181557151991/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2760738959/78125000000 : ℚ),(353374586753/10000000000000 : ℚ)⟩, ⟨(573134332051/1000000000000 : ℚ),(5731343320511/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(169423830043/10000000000000 : ℚ),(42355957511/2500000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-54785350948059/80000000000000 : ℚ), (-7/4 : ℚ), (-13572112479489/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (121095406805109/80000000000000 : ℚ), (11/4 : ℚ), (1993152282979/3200000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(6453935089933/830000000000000 : ℚ), (-554882207176513/4835000000000000 : ℚ), (-32037869245827/24218750000000 : ℚ)]
              pairSlope := ![(372759124359/10375000000000 : ℚ), (154230357776573/302187500000000 : ℚ), (56256619245827/24218750000000 : ℚ)]
              pairLower := ![(-1/8 : ℚ), (49/169 : ℚ), (677/832 : ℚ)]
              pairUpper := ![(53/240 : ℚ), (15/32 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242359151419/2500000000000 : ℚ),(969436605677/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(5504336672959/10000000000000 : ℚ),(17201052103/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141559111007/625000000000 : ℚ),(2264945776113/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(332162639089/10000000000000 : ℚ),(33216263909/1000000000000 : ℚ)⟩, ⟨(70907096879/125000000000 : ℚ),(5672567750321/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(157100557673/10000000000000 : ℚ),(78550278837/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-135339247757877/200000000000000 : ℚ), (-17/10 : ℚ), (-25383638006307/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (60469610892183/40000000000000 : ℚ), (27/10 : ℚ), (105401879973639/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(81109493322481/10718000000000000 : ℚ), (-212826400288849/2770000000000000 : ℚ), (-2485353907519/1953125000000 : ℚ)]
              pairSlope := ![(1032317195839/41867187500000 : ℚ), (71326455113111/173125000000000 : ℚ), (4438478907519/1953125000000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (4/17 : ℚ), (103/128 : ℚ)]
              pairUpper := ![(25/127 : ℚ), (37/88 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(746577588419/10000000000000 : ℚ),(37328879421/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(1399759511393/2500000000000 : ℚ),(5599038045573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(975943333089/5000000000000 : ℚ),(1951886666179/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(100535604409/5000000000000 : ℚ),(201071208819/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(62106632397/5000000000000 : ℚ),(24842652959/2000000000000 : ℚ)⟩, ⟨(240980249031/2500000000000 : ℚ),(7711367969/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-54785350948059/80000000000000 : ℚ), (-7/4 : ℚ), (-9961712460683/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (121095406805109/80000000000000 : ℚ), (11/4 : ℚ), (8185369546299/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(92856626905829/13397500000000000 : ℚ), (-103634079047031/1385000000000000 : ℚ), (-318181638361/244140625000 : ℚ)]
              pairSlope := ![(384614609103/16746875000000 : ℚ), (137635057221299/346250000000000 : ℚ), (562322263361/244140625000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (4/17 : ℚ), (103/128 : ℚ)]
              pairUpper := ![(25/127 : ℚ), (37/88 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711550890047/10000000000000 : ℚ),(11117982657/156250000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(5504336672959/10000000000000 : ℚ),(17201052103/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(930155630261/5000000000000 : ℚ),(1860311260523/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(37407651029/2000000000000 : ℚ),(93519127573/5000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(114518273323/10000000000000 : ℚ),(28629568331/2500000000000 : ℚ)⟩, ⟨(461527301961/5000000000000 : ℚ),(923054603923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 3 (3/4 : ℚ)
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-23241990569579/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (19942324894629/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(1141914626034001/203490000000000000 : ℚ), (-2305927474511751/32530000000000000 : ℚ), (-94836018785491/88750000000000 : ℚ)]
              pairSlope := ![(5463072445771/198720703125000 : ℚ), (835271106641937/2033125000000000 : ℚ), (5632208314999/2773437500000 : ℚ)]
              pairLower := ![(-59/536 : ℚ), (17/82 : ℚ), (49/64 : ℚ)]
              pairUpper := ![(191/1024 : ℚ), (149/336 : ℚ), (207/224 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(683587957927/10000000000000 : ℚ),(85448494741/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1846511564317/10000000000000 : ℚ),(923255782159/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(6463913081/2500000000000 : ℚ),(1034226093/400000000000 : ℚ)⟩, ⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(107394047037/10000000000000 : ℚ),(53697023519/5000000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(8080724180383/10000000000000 : ℚ),(252522630637/312500000000 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-9106354604127/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (38654212629769/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(347345481830771/67830000000000000 : ℚ), (-1122656000102369/16265000000000000 : ℚ), (-387236409910251/355000000000000 : ℚ)]
              pairSlope := ![(422047873397/16560058593750 : ℚ), (403198612026819/1016562500000000 : ℚ), (22757516477339/11093750000000 : ℚ)]
              pairLower := ![(-59/536 : ℚ), (17/82 : ℚ), (49/64 : ℚ)]
              pairUpper := ![(191/1024 : ℚ), (149/336 : ℚ), (207/224 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650453900293/10000000000000 : ℚ),(325226950147/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1757009664989/10000000000000 : ℚ),(175700966499/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1157736871/500000000000 : ℚ),(23154737421/10000000000000 : ℚ)⟩, ⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3085793791/312500000000 : ℚ),(98745401313/10000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(1609779510211/2000000000000 : ℚ),(503056096941/625000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-32692101427783/200000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (123605475555591/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(103731680307693/26555000000000000 : ℚ), (-2305927474511751/32530000000000000 : ℚ), (-1685713310669/1171875000000 : ℚ)]
              pairSlope := ![(1932755911787/20746093750000 : ℚ), (835271106641937/2033125000000000 : ℚ), (2857588310669/1171875000000 : ℚ)]
              pairLower := ![(-43/1072 : ℚ), (17/82 : ℚ), (113/128 : ℚ)]
              pairUpper := ![(69/256 : ℚ), (149/336 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(961532394933/10000000000000 : ℚ),(480766197467/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1144495144033/5000000000000 : ℚ),(2288990288067/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(338741889/2000000000000 : ℚ),(846854723/5000000000000 : ℚ)⟩, ⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-2578029902901/16000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (385764817273/640000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(193633325000277/53110000000000000 : ℚ), (-1122656000102369/16265000000000000 : ℚ), (-346017455587/234375000000 : ℚ)]
              pairSlope := ![(18110860044181/207460937500000 : ℚ), (403198612026819/1016562500000000 : ℚ), (580392455587/234375000000 : ℚ)]
              pairLower := ![(-43/1072 : ℚ), (17/82 : ℚ), (113/128 : ℚ)]
              pairUpper := ![(69/256 : ℚ), (149/336 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23018124133/250000000000 : ℚ),(920724965321/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2191845552687/10000000000000 : ℚ),(136990347043/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(721061981/5000000000000 : ℚ),(1442123963/10000000000000 : ℚ)⟩, ⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-52805135800171/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (33433171611237/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-87316266096739/12335000000000000 : ℚ), (-32786758844881/170000000000000 : ℚ), (-2214557799697/1660156250000 : ℚ)]
            pairSlope := ![(374777302203/1927343750000 : ℚ), (1527632266199/2125000000000 : ℚ), (3874714049697/1660156250000 : ℚ)]
            pairLower := ![(19/512 : ℚ), (7/20 : ℚ), (427/512 : ℚ)]
            pairUpper := ![(43/120 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(310618445883/2000000000000 : ℚ),(194136528677/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3095664038077/10000000000000 : ℚ),(1547832019039/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17159943/125000000000 : ℚ),(1372795441/10000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(3062642975151/5000000000000 : ℚ),(6125285950303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(125200326489/2000000000000 : ℚ),(313000816223/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-4201239590147/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (65795876100977/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-83141034498139/12335000000000000 : ℚ), (-1909362608473/10000000000000 : ℚ), (-2269905630647/1660156250000 : ℚ)]
            pairSlope := ![(35611473063/192734375000 : ℚ), (88099588591/125000000000 : ℚ), (3930061880647/1660156250000 : ℚ)]
            pairLower := ![(19/512 : ℚ), (7/20 : ℚ), (427/512 : ℚ)]
            pairUpper := ![(43/120 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(300088542153/2000000000000 : ℚ),(750221355383/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2990721640953/10000000000000 : ℚ),(1495360820477/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(232868103/2000000000000 : ℚ),(291085129/2500000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(758742264919/1250000000000 : ℚ),(6069938119353/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(118937778313/2000000000000 : ℚ),(297344445783/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-50430707965073/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (32478568971813/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-388926345534103/29330000000000000 : ℚ), (-88557065430881/530000000000000 : ℚ), (-2518884696313/1992187500000 : ℚ)]
            pairSlope := ![(5556781875037/22914062500000 : ℚ), (10949836504107/16562500000000 : ℚ), (4511072196313/1992187500000 : ℚ)]
            pairLower := ![(121/2144 : ℚ), (107/328 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (13/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(741628058309/5000000000000 : ℚ),(1483256116619/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3007274904797/10000000000000 : ℚ),(1503637452399/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1064519447/2500000000000 : ℚ),(4258077789/10000000000000 : ℚ)⟩, ⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-20044551095041/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (63862800893331/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-186365420039381/14665000000000000 : ℚ), (-69964213801601/424000000000000 : ℚ), (-50578830391/39062500000 : ℚ)]
            pairSlope := ![(3318401347507/14321289062500 : ℚ), (34271800136259/53000000000000 : ℚ), (89641330391/39062500000 : ℚ)]
            pairLower := ![(121/2144 : ℚ), (107/328 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (13/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(357938412411/2500000000000 : ℚ),(286350729929/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145142729303/500000000000 : ℚ),(2902854586061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3688006013/10000000000000 : ℚ),(1844003007/5000000000000 : ℚ)⟩, ⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/2 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-1237448151837/40000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (8667215509383/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(11072273670017/1815000000000000 : ℚ), (-161007666050931/6530000000000000 : ℚ), (-132387965948981/235000000000000 : ℚ)]
        pairSlope := ![(-63825001667/907500000000 : ℚ), (51538831689653/204062500000000 : ℚ), (2633638017047/1835937500000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (3/28 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(83/1120 : ℚ), (131/352 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90988834693/5000000000000 : ℚ),(181977669387/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200629988643/2500000000000 : ℚ),(802519954573/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(555267437/625000000000 : ℚ),(8884278993/10000000000000 : ℚ)⟩, ⟨(693373607793/10000000000000 : ℚ),(346686803897/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-2365507052997/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (16392931859689/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(6841561892841/1210000000000000 : ℚ), (-154510171016607/6530000000000000 : ℚ), (-26750213097161/47000000000000 : ℚ)]
        pairSlope := ![(-49739783177/756250000000 : ℚ), (49159947392941/204062500000000 : ℚ), (2635687882641/1835937500000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (3/28 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(83/1120 : ℚ), (131/352 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84482394749/5000000000000 : ℚ),(168964789499/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745133266349/10000000000000 : ℚ),(14902665327/200000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(780036979/1000000000000 : ℚ),(7800369791/10000000000000 : ℚ)⟩, ⟨(659938915117/10000000000000 : ℚ),(329969457559/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-20306659401173/200000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (91585677322539/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(379192015551/80000000000000 : ℚ), (-9014564172177/93125000000000 : ℚ), (-353091734903959/505000000000000 : ℚ)]
        pairSlope := ![(66864197211/1000000000000 : ℚ), (5710849142691/11640625000000 : ℚ), (253497118007/157812500000 : ℚ)]
        pairLower := ![(-1/16 : ℚ), (27/112 : ℚ), (23/40 : ℚ)]
        pairUpper := ![(19/80 : ℚ), (85/176 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149313672067/2500000000000 : ℚ),(597254688269/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212003882691/1250000000000 : ℚ),(1696031061529/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(2244415093641/10000000000000 : ℚ),(1122207546821/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(206201470319/10000000000000 : ℚ),(2577518379/125000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-7936406268893/80000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (35415450523937/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(350757785743/80000000000000 : ℚ), (-282362656952963/2980000000000000 : ℚ), (-28634707659221/40400000000000 : ℚ)]
        pairSlope := ![(62339057147/1000000000000 : ℚ), (88652388752851/186250000000000 : ℚ), (2544476529681/1578125000000 : ℚ)]
        pairLower := ![(-1/16 : ℚ), (27/112 : ℚ), (23/40 : ℚ)]
        pairUpper := ![(19/80 : ℚ), (85/176 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283443081031/5000000000000 : ℚ),(566886162063/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1609793205633/10000000000000 : ℚ),(804896602817/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(1091582531891/5000000000000 : ℚ),(2183165063783/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(191899983941/10000000000000 : ℚ),(95949991971/5000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-14603438491329/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (74417500051983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(542607427157347/107430000000000000 : ℚ), (-40738060505611/1049500000000000 : ℚ), (-5277637429496749/4930000000000000 : ℚ)]
            pairSlope := ![(155598935401/167859375000000 : ℚ), (95311742525153/327968750000000 : ℚ), (19608411567701/9628906250000 : ℚ)]
            pairLower := ![(-19/136 : ℚ), (13/83 : ℚ), (267/352 : ℚ)]
            pairUpper := ![(319/2240 : ℚ), (131/352 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214756448401/5000000000000 : ℚ),(429512896803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689050926407/5000000000000 : ℚ),(275620370563/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(67009472907/10000000000000 : ℚ),(16752368227/2500000000000 : ℚ)⟩, ⟨(474149409787/1000000000000 : ℚ),(4741494097871/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(25914044433/5000000000000 : ℚ),(51828088867/10000000000000 : ℚ)⟩, ⟨(693373607793/10000000000000 : ℚ),(346686803897/5000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-5672689190809/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (28601495510401/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(491992079413283/107430000000000000 : ℚ), (-588946887877169/15742500000000000 : ℚ), (-2693929197284879/2465000000000000 : ℚ)]
            pairSlope := ![(143696535647/167859375000000 : ℚ), (273380350763641/983906250000000 : ℚ), (39619230281521/19257812500000 : ℚ)]
            pairLower := ![(-19/136 : ℚ), (13/83 : ℚ), (267/352 : ℚ)]
            pairUpper := ![(319/2240 : ℚ), (131/352 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6331126329/156250000000 : ℚ),(405192085057/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260013595549/2000000000000 : ℚ),(650033988873/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(61077248603/10000000000000 : ℚ),(15269312151/2500000000000 : ℚ)⟩, ⟨(935284290653/2000000000000 : ℚ),(2338210726633/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23507818683/5000000000000 : ℚ),(47015637367/10000000000000 : ℚ)⟩, ⟨(659938915117/10000000000000 : ℚ),(329969457559/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-20644435213143/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (92541930839217/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(12134255021957/2342500000000000 : ℚ), (-40738060505611/1049500000000000 : ℚ), (-1900260358033/1328125000000 : ℚ)]
            pairSlope := ![(5417843442207/117125000000000 : ℚ), (95311742525153/327968750000000 : ℚ), (3228385358033/1328125000000 : ℚ)]
            pairLower := ![(-23/272 : ℚ), (13/83 : ℚ), (619/704 : ℚ)]
            pairUpper := ![(59/280 : ℚ), (131/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607189270973/10000000000000 : ℚ),(303594635487/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(342747891997/2000000000000 : ℚ),(856869729993/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6343064399/5000000000000 : ℚ),(12686128799/10000000000000 : ℚ)⟩, ⟨(67009472907/10000000000000 : ℚ),(16752368227/2500000000000 : ℚ)⟩, ⟨(7065104219969/10000000000000 : ℚ),(706510421997/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(149270417257/10000000000000 : ℚ),(74635208629/5000000000000 : ℚ)⟩, ⟨(693373607793/10000000000000 : ℚ),(346686803897/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-8070883700373/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (35796160131347/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(133652959303643/28110000000000000 : ℚ), (-588946887877169/15742500000000000 : ℚ), (-2437624678021/1660156250000 : ℚ)]
            pairSlope := ![(471822706943/10980468750000 : ℚ), (273380350763641/983906250000000 : ℚ), (4097780928021/1660156250000 : ℚ)]
            pairLower := ![(-23/272 : ℚ), (13/83 : ℚ), (619/704 : ℚ)]
            pairUpper := ![(59/280 : ℚ), (131/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288245846441/5000000000000 : ℚ),(576491692883/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(406774546947/2500000000000 : ℚ),(1627098187789/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175189103/156250000000 : ℚ),(11212102593/10000000000000 : ℚ)⟩, ⟨(61077248603/10000000000000 : ℚ),(15269312151/2500000000000 : ℚ)⟩, ⟨(7019795688711/10000000000000 : ℚ),(877474461089/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4315274903/312500000000 : ℚ),(138088796897/10000000000000 : ℚ)⟩, ⟨(659938915117/10000000000000 : ℚ),(329969457559/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-9674718743853/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (11484622666377/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(166761574118699/37690000000000000 : ℚ), (-17764825586331/890000000000000 : ℚ), (-326650400691861/312500000000000 : ℚ)]
            pairSlope := ![(-889597679121/117781250000000 : ℚ), (11610794575611/55625000000000 : ℚ), (9799371105557/4882812500000 : ℚ)]
            pairLower := ![(-7/48 : ℚ), (3/28 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(575/4672 : ℚ), (57/176 : ℚ), (653/704 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35568818911/1250000000000 : ℚ),(284550551289/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1063390987627/10000000000000 : ℚ),(265847746907/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5526031639/1000000000000 : ℚ),(55260316391/10000000000000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(6989973419/2000000000000 : ℚ),(4368733387/1250000000000 : ℚ)⟩, ⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(8162428870743/10000000000000 : ℚ),(1020303608843/1250000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-3729587407459/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (21902262460397/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(37727171954489/9422500000000000 : ℚ), (-16953690145103/890000000000000 : ℚ), (-1333315639657803/1250000000000000 : ℚ)]
            pairSlope := ![(-4098496714749/588906250000000 : ℚ), (33017277466019/166875000000000 : ℚ), (39582987023811/19531250000000 : ℚ)]
            pairLower := ![(-7/48 : ℚ), (3/28 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(575/4672 : ℚ), (57/176 : ℚ), (653/704 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266399100531/10000000000000 : ℚ),(66599775133/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(995557384563/10000000000000 : ℚ),(248889346141/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(50188730119/10000000000000 : ℚ),(1254718253/250000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(122945833/39062500000 : ℚ),(31474133249/10000000000000 : ℚ)⟩, ⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(8131795265681/10000000000000 : ℚ),(4065897632841/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-14240622914783/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (73247980523067/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2518531104679/542500000000000 : ℚ), (-17764825586331/890000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
            pairSlope := ![(6436798811213/203437500000000 : ℚ), (11610794575611/55625000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (3/28 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(27/146 : ℚ), (57/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418841850433/10000000000000 : ℚ),(209420925217/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16955551047/125000000000 : ℚ),(1356444083761/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(104937195339/10000000000000 : ℚ),(5246859767/500000000000 : ℚ)⟩, ⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-1105835454001/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (28138891520553/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1836955892007/434000000000000 : ℚ), (-16953690145103/890000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
            pairSlope := ![(1190690738263/40687500000000 : ℚ), (33017277466019/166875000000000 : ℚ), (1536683753763/625000000000 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (3/28 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(27/146 : ℚ), (57/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39494123357/1000000000000 : ℚ),(394941233571/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1279040523661/10000000000000 : ℚ),(639520261831/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48222531157/5000000000000 : ℚ),(19289012463/2000000000000 : ℚ)⟩, ⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-38079068077197/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (27213008618943/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15270850247173/3105000000000000 : ℚ), (-3491763215165817/26915000000000000 : ℚ), (-12660577401831/9628906250000 : ℚ)]
            pairSlope := ![(7769431871441/48515625000000 : ℚ), (187996448811303/336437500000000 : ℚ), (22289483651831/9628906250000 : ℚ)]
            pairLower := ![(1/32 : ℚ), (52/171 : ℚ), (2323/2816 : ℚ)]
            pairUpper := ![(43/134 : ℚ), (85/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139996573813/1250000000000 : ℚ),(223994518101/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157482688767/625000000000 : ℚ),(2519723020273/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(401901409921/10000000000000 : ℚ),(200950704961/5000000000000 : ℚ)⟩, ⟨(5947366608757/10000000000000 : ℚ),(2973683304379/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(464709846349/10000000000000 : ℚ),(9294196927/200000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-15056643213357/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (53231439919361/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3614504100011/776250000000000 : ℚ), (-1715685686977557/13457500000000000 : ℚ), (-25947675501091/19257812500000 : ℚ)]
            pairSlope := ![(29366775975529/194062500000000 : ℚ), (1829446287299829/3364375000000000 : ℚ), (45205488001091/19257812500000 : ℚ)]
            pairLower := ![(1/32 : ℚ), (52/171 : ℚ), (2323/2816 : ℚ)]
            pairUpper := ![(43/134 : ℚ), (85/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537737257619/5000000000000 : ℚ),(1075474515239/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96784436217/400000000000 : ℚ),(1209805452713/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(378677840179/10000000000000 : ℚ),(18933892009/500000000000 : ℚ)⟩, ⟨(2945205090859/5000000000000 : ℚ),(5890410181719/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(439035923607/10000000000000 : ℚ),(54879490451/1250000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-1462322247101/8000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (132617273410107/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-599539770627949/68410000000000000 : ℚ), (-51291728090309/457500000000000 : ℚ), (-7066198008381/5644531250000 : ℚ)]
            pairSlope := ![(82471495975557/427562500000000 : ℚ), (46941954650357/91500000000000 : ℚ), (12710729258381/5644531250000 : ℚ)]
            pairLower := ![(211/4512 : ℚ), (47/166 : ℚ), (1119/1408 : ℚ)]
            pairUpper := ![(7/20 : ℚ), (79/170 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268809236599/2500000000000 : ℚ),(1075236946397/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30698442919/125000000000 : ℚ),(2455875433521/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(512620629/2000000000000 : ℚ),(1281551573/5000000000000 : ℚ)⟩, ⟨(331415166217/10000000000000 : ℚ),(165707583109/5000000000000 : ℚ)⟩, ⟨(1075583326663/2000000000000 : ℚ),(1344479158329/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(1262935173453/10000000000000 : ℚ),(631467586727/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-14444320182051/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (10368690316149/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-570719530784469/68410000000000000 : ℚ), (-938511531527561/8540000000000000 : ℚ), (-28940426301789/22578125000000 : ℚ)]
            pairSlope := ![(78286962886599/427562500000000 : ℚ), (425325515433781/854000000000000 : ℚ), (51518551301789/22578125000000 : ℚ)]
            pairLower := ![(211/4512 : ℚ), (47/166 : ℚ), (1119/1408 : ℚ)]
            pairUpper := ![(7/20 : ℚ), (79/170 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1031737155859/10000000000000 : ℚ),(51586857793/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2356520526397/10000000000000 : ℚ),(1178260263199/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(439836987/2000000000000 : ℚ),(274898117/1250000000000 : ℚ)⟩, ⟨(62230295449/2000000000000 : ℚ),(155575738623/5000000000000 : ℚ)⟩, ⟨(26582476681/50000000000 : ℚ),(5316495336201/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(607729015129/5000000000000 : ℚ),(1215458030259/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-26082542122383/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (107219925420327/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-112887027021883/35290000000000000 : ℚ), (-35465773120263/415000000000000 : ℚ), (-3055973817445127/2690000000000000 : ℚ)]
            pairSlope := ![(34424679394311/275703125000000 : ℚ), (11504638033119/25937500000000 : ℚ), (17727399007879/8406250000000 : ℚ)]
            pairLower := ![(5/192 : ℚ), (27/112 : ℚ), (63/80 : ℚ)]
            pairUpper := ![(649/2336 : ℚ), (39/88 : ℚ), (331/352 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(767133591833/10000000000000 : ℚ),(383566795917/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39711083489/200000000000 : ℚ),(1985554174451/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(263800551/5000000000000 : ℚ),(527601103/10000000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(327911415553/625000000000 : ℚ),(5246582648849/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7872705871/250000000000 : ℚ),(314908234841/10000000000000 : ℚ)⟩, ⟨(222229249621/2000000000000 : ℚ),(555573124053/5000000000000 : ℚ)⟩, ⟨(4234873052413/5000000000000 : ℚ),(8469746104827/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-10241144619353/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (41653728769719/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-21219933913803/7058000000000000 : ℚ), (-34614119128007/415000000000000 : ℚ), (-3123023220190747/2690000000000000 : ℚ)]
            pairSlope := ![(32295339094419/275703125000000 : ℚ), (16687863954839/38906250000000 : ℚ), (17926970071901/8406250000000 : ℚ)]
            pairLower := ![(5/192 : ℚ), (27/112 : ℚ), (63/80 : ℚ)]
            pairUpper := ![(649/2336 : ℚ), (39/88 : ℚ), (331/352 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22859697811/312500000000 : ℚ),(731510329953/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(946675653857/5000000000000 : ℚ),(378670261543/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(219815917/5000000000000 : ℚ),(87926367/2000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(1296071782461/2500000000000 : ℚ),(1036857425969/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(73843558859/2500000000000 : ℚ),(295374235437/10000000000000 : ℚ)⟩, ⟨(1066842530653/10000000000000 : ℚ),(533421265327/5000000000000 : ℚ)⟩, ⟨(4221868116913/5000000000000 : ℚ),(8443736233827/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-32860641814243/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (124006314739977/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-899637724491/71875000000000 : ℚ), (-35465773120263/415000000000000 : ℚ), (-1553641798287/1062500000000 : ℚ)]
            pairSlope := ![(5093572598227/26953125000000 : ℚ), (11504638033119/25937500000000 : ℚ), (2616141798287/1062500000000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (27/112 : ℚ), (143/160 : ℚ)]
            pairUpper := ![(24/73 : ℚ), (39/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(966489465123/10000000000000 : ℚ),(241622366281/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91856529437/400000000000 : ℚ),(1148206617963/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(461491137607/625000000000 : ℚ),(7383858201713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(496133588847/10000000000000 : ℚ),(31008349303/625000000000 : ℚ)⟩, ⟨(222229249621/2000000000000 : ℚ),(555573124053/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-12957837054103/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (48381583264729/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-260495531493/21875000000000 : ℚ), (-34614119128007/415000000000000 : ℚ), (-1594996694221/1062500000000 : ℚ)]
            pairSlope := ![(1468065977101/8203125000000 : ℚ), (16687863954839/38906250000000 : ℚ), (2657496694221/1062500000000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (27/112 : ℚ), (143/160 : ℚ)]
            pairUpper := ![(24/73 : ℚ), (39/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(925559789577/10000000000000 : ℚ),(462779894789/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2199162875669/10000000000000 : ℚ),(219916287567/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(3671251652889/5000000000000 : ℚ),(7342503305779/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(469291890319/10000000000000 : ℚ),(5866148629/125000000000 : ℚ)⟩, ⟨(1066842530653/10000000000000 : ℚ),(533421265327/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-8042057198067/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (51114676321377/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2736123947761/227000000000000 : ℚ), (-685373359964647/16470000000000000 : ℚ), (-231672462718989/650000000000000 : ℚ)]
          pairSlope := ![(-824979140343/17734375000000 : ℚ), (3344653087133/10293750000000 : ℚ), (11569862256001/10156250000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (11/76 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(83/576 : ℚ), (133/320 : ℚ), (363/448 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236531094059/10000000000000 : ℚ),(11826554703/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37862723201/400000000000 : ℚ),(473284040013/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(53502015663/10000000000000 : ℚ),(3343875979/625000000000 : ℚ)⟩, ⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩, ⟨(5666269801967/10000000000000 : ℚ),(354141862623/625000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-3089605969503/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (19429487952061/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(25333612545379/2270000000000000 : ℚ), (-165666247955227/4117500000000000 : ℚ), (-58112630479019/162500000000000 : ℚ)]
          pairSlope := ![(-12122448606/277099609375 : ℚ), (4013900601619/12867187500000 : ℚ), (11510544448249/10156250000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (11/76 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(83/576 : ℚ), (133/320 : ℚ), (363/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220686140677/10000000000000 : ℚ),(110343070339/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35326341731/400000000000 : ℚ),(220789635819/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(379396181/78125000000 : ℚ),(48562711169/10000000000000 : ℚ)⟩, ⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩, ⟨(140174394577/250000000000 : ℚ),(5606975783081/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-3488567427757/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (6042217142241/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11650285897/1350000000000 : ℚ), (-18718385641957/1730000000000000 : ℚ), (-381846800813457/1090000000000000 : ℚ)]
          pairSlope := ![(-2032186042793/33750000000000 : ℚ), (2461090206851/13515625000000 : ℚ), (1195292599287/1064453125000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/16 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(2/19 : ℚ), (107/328 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12825615543/1250000000000 : ℚ),(20520984869/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(559464550207/10000000000000 : ℚ),(8741633597/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-1319672059367/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (11307459361341/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(718941452863/90000000000000 : ℚ), (-2223600121477/216250000000000 : ℚ), (-95742389706841/272500000000000 : ℚ)]
          pairSlope := ![(-634898184613/11250000000000 : ℚ), (18633527534489/108125000000000 : ℚ), (4754406844799/4257812500000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/16 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(2/19 : ℚ), (107/328 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94262289953/10000000000000 : ℚ),(47131144977/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102795085103/2000000000000 : ℚ),(128493856379/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-23466142369851/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (100316027918151/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(7150104450351/1030000000000000 : ℚ), (-1411160700377/11250000000000 : ℚ), (-798756218473/1600000000000 : ℚ)]
          pairSlope := ![(657238994559/6437500000000 : ℚ), (6646775160343/11671875000000 : ℚ), (1676015059903/1250000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (83/304 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(85/288 : ℚ), (83/160 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138036131587/2000000000000 : ℚ),(43136291121/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(928852110353/5000000000000 : ℚ),(1857704220707/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(370741653441/10000000000000 : ℚ),(185370826721/5000000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-9195812989759/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (38895428419881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6693384534393/1030000000000000 : ℚ), (-3699762479801/30000000000000 : ℚ), (-10067060580551/20000000000000 : ℚ)]
          pairSlope := ![(619045484679/6437500000000 : ℚ), (8634409088837/15562500000000 : ℚ), (2511319438673/1875000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (83/304 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(85/288 : ℚ), (83/160 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(656843784981/10000000000000 : ℚ),(328421892491/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353594803817/2000000000000 : ℚ),(883987009543/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(69759394131/2000000000000 : ℚ),(10899905333/312500000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-12269975748297/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (13338220136589/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(867444305929/260000000000000 : ℚ), (-110339826975557/1587500000000000 : ℚ), (-15508079018807/36500000000000 : ℚ)]
            pairSlope := ![(721613460067/16250000000000 : ℚ), (40554479233071/99218750000000 : ℚ), (3371151486219/2851562500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (13/64 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(59/304 : ℚ), (73/164 : ℚ), (193/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180440819827/5000000000000 : ℚ),(72176327931/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1235020383017/10000000000000 : ℚ),(617510191509/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(23909569213/2000000000000 : ℚ),(59773923033/5000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(2331990797699/5000000000000 : ℚ),(4663981595399/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-4750916046629/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (25549437274581/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(198393729999/65000000000000 : ℚ), (-17187490927213/254000000000000 : ℚ), (-311587981424849/730000000000000 : ℚ)]
            pairSlope := ![(66662179497/1625000000000 : ℚ), (7830151651247/19843750000000 : ℚ), (1676900282469/1425781250000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (13/64 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(59/304 : ℚ), (73/164 : ℚ), (193/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169675573093/5000000000000 : ℚ),(339351146187/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232267611587/2000000000000 : ℚ),(72583628621/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11013888539/1000000000000 : ℚ),(110138885391/10000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(287410554459/625000000000 : ℚ),(919713774269/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-18387256611319/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (86035355515089/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(68130944247/102500000000000 : ℚ), (-110339826975557/1587500000000000 : ℚ), (-203340252050587/300000000000000 : ℚ)]
            pairSlope := ![(5167938865239/51250000000000 : ℚ), (40554479233071/99218750000000 : ℚ), (3628626956141/2343750000000 : ℚ)]
            pairLower := ![(-1/152 : ℚ), (13/64 : ℚ), (77/128 : ℚ)]
            pairUpper := ![(5/19 : ℚ), (73/164 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(540801665037/10000000000000 : ℚ),(270400832519/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1593247324353/10000000000000 : ℚ),(796623662177/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6426763/5000000000000 : ℚ),(12853527/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-7173048988137/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (33208068770239/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(63711407951/102500000000000 : ℚ), (-17187490927213/254000000000000 : ℚ), (-2573919633319/3750000000000 : ℚ)]
            pairSlope := ![(1208569564227/12812500000000 : ℚ), (7830151651247/19843750000000 : ℚ), (72745211603/46875000000 : ℚ)]
            pairLower := ![(-1/152 : ℚ), (13/64 : ℚ), (77/128 : ℚ)]
            pairUpper := ![(5/19 : ℚ), (73/164 : ℚ), (107/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64045080251/1250000000000 : ℚ),(512360642009/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(754728835687/5000000000000 : ℚ),(12075661371/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9998391/10000000000000 : ℚ),(1249799/1250000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (5/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-19582095634119/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (89514303302169/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(13005149637467/1810000000000000 : ℚ), (-685373359964647/16470000000000000 : ℚ), (-439424771077673/487500000000000 : ℚ)]
          pairSlope := ![(2263124362149/35351562500000 : ℚ), (3344653087133/10293750000000 : ℚ), (875972785807/476074218750 : ℚ)]
          pairLower := ![(-5/56 : ℚ), (11/76 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(95/384 : ℚ), (133/320 : ℚ), (811/896 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(575943989237/10000000000000 : ℚ),(287971994619/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1657672283373/10000000000000 : ℚ),(828836141687/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2877858533/125000000000 : ℚ),(230228682641/10000000000000 : ℚ)⟩, ⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩, ⟨(7640551023507/10000000000000 : ℚ),(1910137755877/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-7648078987273/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (34591184645611/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6018673102399/905000000000000 : ℚ), (-165666247955227/4117500000000000 : ℚ), (-596344551473539/650000000000000 : ℚ)]
          pairSlope := ![(1058806011837/17675781250000 : ℚ), (4013900601619/12867187500000 : ℚ), (4706276432529/2539062500000 : ℚ)]
          pairLower := ![(-5/56 : ℚ), (11/76 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(95/384 : ℚ), (133/320 : ℚ), (811/896 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68286419529/1250000000000 : ℚ),(546291356233/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3930816437/25000000000 : ℚ),(1572326574801/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(214698518441/10000000000000 : ℚ),(107349259221/5000000000000 : ℚ)⟩, ⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩, ⟨(3801284080491/5000000000000 : ℚ),(7602568160983/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-6224408162797/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (119833852486329/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(532594144267/362500000000000 : ℚ), (-685373359964647/16470000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
          pairSlope := ![(3720719961189/22656250000000 : ℚ), (3344653087133/10293750000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
          pairLower := ![(-1/112 : ℚ), (11/76 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(101/288 : ℚ), (133/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457677070793/5000000000000 : ℚ),(915354141587/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2219145416413/10000000000000 : ℚ),(1109572708207/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(590619786477/10000000000000 : ℚ),(295309893239/5000000000000 : ℚ)⟩, ⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-12259912088351/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (46706638491711/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5052439387029/3625000000000000 : ℚ), (-165666247955227/4117500000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
          pairSlope := ![(17654159565189/113281250000000 : ℚ), (4013900601619/12867187500000 : ℚ), (3732592816247/1562500000000 : ℚ)]
          pairLower := ![(-1/112 : ℚ), (11/76 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(101/288 : ℚ), (133/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(875708006309/10000000000000 : ℚ),(87570800631/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42460580447/200000000000 : ℚ),(2123029022351/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(560472665307/10000000000000 : ℚ),(140118166327/2500000000000 : ℚ)⟩, ⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-40144063274063/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (140665349628297/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-343137768741879/20570000000000000 : ℚ), (-1411160700377/11250000000000 : ℚ), (-1209739860881/1200000000000 : ℚ)]
          pairSlope := ![(381007396749/1607031250000 : ℚ), (6646775160343/11671875000000 : ℚ), (920811734893/468750000000 : ℚ)]
          pairLower := ![(83/1120 : ℚ), (83/304 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(73/192 : ℚ), (83/160 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1180707743353/10000000000000 : ℚ),(590353871677/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520982776401/2000000000000 : ℚ),(1302456941003/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(555267437/625000000000 : ℚ),(8884278993/10000000000000 : ℚ)⟩, ⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(91826581719/1250000000000 : ℚ),(734612653753/10000000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-3177736591307/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (55085018935859/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-328639110295157/20570000000000000 : ℚ), (-3699762479801/30000000000000 : ℚ), (-30842307494351/30000000000000 : ℚ)]
          pairSlope := ![(7267443664719/32140625000000 : ℚ), (8634409088837/15562500000000 : ℚ), (929304139723/468750000000 : ℚ)]
          pairLower := ![(83/1120 : ℚ), (83/304 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(73/192 : ℚ), (83/160 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226981185093/2000000000000 : ℚ),(567452962733/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(625966124271/2500000000000 : ℚ),(500772899417/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(780036979/1000000000000 : ℚ),(7800369791/10000000000000 : ℚ)⟩, ⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(174984465417/2500000000000 : ℚ),(699937861669/10000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-10908693769687/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (170609937653493/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-393975007236113/8136250000000000 : ℚ), (-1411160700377/11250000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
          pairSlope := ![(76564400057271/203406250000000 : ℚ), (6646775160343/11671875000000 : ℚ), (399224181153/166015625000 : ℚ)]
          pairLower := ![(319/2240 : ℚ), (83/304 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(67/144 : ℚ), (83/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1604219672011/10000000000000 : ℚ),(401054918003/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3159443289879/10000000000000 : ℚ),(78986082247/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25914044433/5000000000000 : ℚ),(51828088867/10000000000000 : ℚ)⟩, ⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-21710735528899/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (67191743277307/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1530197947702697/32545000000000000 : ℚ), (-3699762479801/30000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
          pairSlope := ![(73871300166741/203406250000000 : ℚ), (8634409088837/15562500000000 : ℚ), (810528835241/332031250000 : ℚ)]
          pairLower := ![(319/2240 : ℚ), (83/304 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(67/144 : ℚ), (83/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550766823491/10000000000000 : ℚ),(387691705873/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(381771268621/1250000000000 : ℚ),(3054170148969/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23507818683/5000000000000 : ℚ),(47015637367/10000000000000 : ℚ)⟩, ⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-1942006367477/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (57554992483263/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11651349669719/1870000000000000 : ℚ), (-18718385641957/1730000000000000 : ℚ), (-48767270657291/54500000000000 : ℚ)]
          pairSlope := ![(1520412035653/58437500000000 : ℚ), (2461090206851/13515625000000 : ℚ), (1948410155451/1064453125000 : ℚ)]
          pairLower := ![(-9/76 : ℚ), (1/16 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(115/608 : ℚ), (107/328 : ℚ), (461/512 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142794585843/5000000000000 : ℚ),(285589171687/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532916597067/5000000000000 : ℚ),(213166638827/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7874048491/2500000000000 : ℚ),(6299238793/2000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(111517880051/10000000000000 : ℚ),(27879470013/2500000000000 : ℚ)⟩, ⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-748690621467/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (21954044859967/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(10643399389129/1870000000000000 : ℚ), (-2223600121477/216250000000000 : ℚ), (-992582269202711/1090000000000000 : ℚ)]
          pairSlope := ![(88230516353/3652343750000 : ℚ), (18633527534489/108125000000000 : ℚ), (49061133342/26611328125 : ℚ)]
          pairLower := ![(-9/76 : ℚ), (1/16 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(115/608 : ℚ), (107/328 : ℚ), (461/512 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53477901533/2000000000000 : ℚ),(133694753833/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498955564999/5000000000000 : ℚ),(997911129999/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14154662757/5000000000000 : ℚ),(5661865103/2000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(51304353853/5000000000000 : ℚ),(102608707707/10000000000000 : ℚ)⟩, ⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (11/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-19417578181481/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (89040052403361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(108316116733369/33810000000000000 : ℚ), (-109648989977827/5722000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(207731457658951/2113125000000000 : ℚ), (74266731475443/357625000000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(-37/1168 : ℚ), (4/39 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(83/304 : ℚ), (107/328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57110524063/1000000000000 : ℚ),(571105240631/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1648889859321/10000000000000 : ℚ),(824444929661/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(895465749/10000000000000 : ℚ),(3581863/40000000000 : ℚ)⟩, ⟨(5341061101/2500000000000 : ℚ),(4272848881/2000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(242910800987/5000000000000 : ℚ),(19432864079/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-7582639449277/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (34402543513877/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(33749712484991/11270000000000000 : ℚ), (-130780198754179/7152500000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(6491181863281/70437500000000 : ℚ), (352015110565599/1788125000000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(-37/1168 : ℚ), (4/39 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(83/304 : ℚ), (107/328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270808551759/5000000000000 : ℚ),(541617103519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1563751977903/10000000000000 : ℚ),(97734498619/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(376753181/5000000000000 : ℚ),(753506363/10000000000000 : ℚ)⟩, ⟨(19065021827/10000000000000 : ℚ),(4766255457/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(459359093829/10000000000000 : ℚ),(45935909383/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-13445174803187/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (14128904846511/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(34529606123237/8590000000000000 : ℚ), (-12699260204891/1465000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(74812959386997/1073750000000000 : ℚ), (27041921865073/183125000000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(-1/19 : ℚ), (1/16 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(37/156 : ℚ), (47/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395446317739/10000000000000 : ℚ),(19772315887/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163528991279/1250000000000 : ℚ),(1308231930233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(331415166217/10000000000000 : ℚ),(165707583109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-5214776636703/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (27109878126551/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(31965276637467/8590000000000000 : ℚ), (-11994817555521/1465000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(27883054129281/429500000000000 : ℚ), (5084059834767/36625000000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(-1/19 : ℚ), (1/16 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(37/156 : ℚ), (47/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(372484045477/10000000000000 : ℚ),(186242022739/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123226718757/1000000000000 : ℚ),(1232267187571/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(62230295449/2000000000000 : ℚ),(155575738623/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-29289083429309/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (115340291482959/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1308551927667847/120290000000000000 : ℚ), (-58983568876111/700000000000000 : ℚ), (-5011017788999/5000000000000 : ℚ)]
            pairSlope := ![(140113345150967/751812500000000 : ℚ), (77330821359207/175000000000000 : ℚ), (718346029199/367187500000 : ℚ)]
            pairLower := ![(143/2336 : ℚ), (37/156 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(101/304 : ℚ), (73/164 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13460056723/156250000000 : ℚ),(861443630273/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1067965661879/5000000000000 : ℚ),(2135931323759/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5303110021/10000000000000 : ℚ),(2651555011/5000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(255199040863/5000000000000 : ℚ),(510398081727/10000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(992076893997/1250000000000 : ℚ),(7936615151977/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-11524892382469/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (44904715021111/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-77775531285149/7518125000000000 : ℚ), (-31246980387353/380000000000000 : ℚ), (-5109621873853/5000000000000 : ℚ)]
            pairSlope := ![(663577283885177/3759062500000000 : ℚ), (40593886683519/95000000000000 : ℚ), (3624393192979/1835937500000 : ℚ)]
            pairLower := ![(143/2336 : ℚ), (37/156 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(101/304 : ℚ), (73/164 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(411603299373/5000000000000 : ℚ),(823206598747/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40822468201/200000000000 : ℚ),(2041123410051/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2305917693/5000000000000 : ℚ),(4611835387/10000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(483038139557/10000000000000 : ℚ),(241519069779/5000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(1975680554297/2500000000000 : ℚ),(7902722217189/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-7985450676667/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (140186537365419/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8041066387418821/246990000000000000 : ℚ), (-58983568876111/700000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(1130458087481867/3859218750000000 : ℚ), (77330821359207/175000000000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(575/4672 : ℚ), (37/156 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(61/152 : ℚ), (73/164 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1174330981861/10000000000000 : ℚ),(587165490931/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324505873531/1250000000000 : ℚ),(2596046988249/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6989973419/2000000000000 : ℚ),(4368733387/1250000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-15801286699363/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (10978401859161/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-645875149013477/20582500000000000 : ℚ), (-31246980387353/380000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(360890053672667/1286406250000000 : ℚ), (40593886683519/95000000000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(575/4672 : ℚ), (37/156 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(61/152 : ℚ), (73/164 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1128663335667/10000000000000 : ℚ),(282165833917/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2495091331627/10000000000000 : ℚ),(623772832907/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(122945833/39062500000 : ℚ),(31474133249/10000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-23208898039167/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (99622211162607/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-26329080338279/3435000000000000 : ℚ), (-337608405603809/5485000000000000 : ℚ), (-1273020251459557/1275000000000000 : ℚ)]
            pairSlope := ![(20783543601587/128812500000000 : ℚ), (63348145692419/171406250000000 : ℚ), (19436096699173/9960937500000 : ℚ)]
            pairLower := ![(15/304 : ℚ), (13/64 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(129/416 : ℚ), (34/83 : ℚ), (1289/1408 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(682614648209/10000000000000 : ℚ),(68261464821/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184485576227/1000000000000 : ℚ),(1844855762271/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(592540063/2000000000000 : ℚ),(740675079/2500000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21184110321/500000000000 : ℚ),(423682206421/10000000000000 : ℚ)⟩, ⟨(898425823949/10000000000000 : ℚ),(17968516479/200000000000 : ℚ)⟩, ⟨(7878720769467/10000000000000 : ℚ),(1969680192367/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-9093148813277/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (1544741266519/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4986432057137/687000000000000 : ℚ), (-40965302009737/685625000000000 : ℚ), (-216328482026153/212500000000000 : ℚ)]
            pairSlope := ![(24517314039569/161015625000000 : ℚ), (30476650104923/85703125000000 : ℚ), (13074169097473/6640625000000 : ℚ)]
            pairLower := ![(15/304 : ℚ), (13/64 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(129/416 : ℚ), (34/83 : ℚ), (1289/1408 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324755314759/5000000000000 : ℚ),(649510629519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(877693901431/5000000000000 : ℚ),(1755387802863/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2548875409/10000000000000 : ℚ),(254887541/1000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(399590398317/10000000000000 : ℚ),(199795199159/5000000000000 : ℚ)⟩, ⟨(859215826159/10000000000000 : ℚ),(10740197827/125000000000 : ℚ)⟩, ⟨(3922005752669/5000000000000 : ℚ),(7844011505339/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-6344898455047/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (121289220054801/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-23813442432241/987500000000000 : ℚ), (-337608405603809/5485000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(495452288999109/1975000000000000 : ℚ), (63348145692419/171406250000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(2/19 : ℚ), (13/64 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(29/78 : ℚ), (34/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(933073302211/10000000000000 : ℚ),(233268325553/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2246096667681/10000000000000 : ℚ),(1123048333841/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(898425823949/10000000000000 : ℚ),(17968516479/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-12501673858447/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (9458134507921/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18278193922783/790000000000000 : ℚ), (-40965302009737/685625000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(47252652447117/197500000000000 : ℚ), (30476650104923/85703125000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(2/19 : ℚ), (13/64 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(29/78 : ℚ), (34/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(892976704173/10000000000000 : ℚ),(446488352087/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2149576024527/10000000000000 : ℚ),(134348501533/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(859215826159/10000000000000 : ℚ),(10740197827/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1/4,0] : Fin 4 → ℝ) i) ((![3/4,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1/2,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1/2,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart033
end

section
namespace HlawkaHalfFarEta12CoverPart045
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ)) 0 (31/32 : ℚ)) 3 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellData : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-532785275943/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (9253985160429/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10406395048331/5735000000000000 : ℚ), (12838578552003/7422500000000000 : ℚ), (-253472141230459/317500000000000 : ℚ)]
          pairSlope := ![(-3094944757339/89609375000000 : ℚ), (33791275282479/1855625000000000 : ℚ), (16769020150701/9921875000000 : ℚ)]
          pairLower := ![(-7/43 : ℚ), (-11/174 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(251/5504 : ℚ), (23/176 : ℚ), (743/896 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15670155173/10000000000000 : ℚ),(7835077587/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171370095563/10000000000000 : ℚ),(42842523891/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(74370359009/10000000000000 : ℚ),(7437035901/1000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(149681221/625000000000 : ℚ),(2394899537/10000000000000 : ℚ)⟩, ⟨(4109424011/1000000000000 : ℚ),(41094240111/10000000000000 : ℚ)⟩, ⟨(3015839154959/5000000000000 : ℚ),(6031678309919/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-194651720043/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (3345142573949/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4721531043647/2867500000000000 : ℚ), (11503318972557/7422500000000000 : ℚ), (-1029408333062813/1270000000000000 : ℚ)]
          pairSlope := ![(-708050530157/22402343750000 : ℚ), (30700463975577/1855625000000000 : ℚ), (1684798504053/992187500000 : ℚ)]
          pairLower := ![(-7/43 : ℚ), (-11/174 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(251/5504 : ℚ), (23/176 : ℚ), (743/896 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13903694287/10000000000000 : ℚ),(868980893/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152051935179/10000000000000 : ℚ),(7602596759/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(67917447731/10000000000000 : ℚ),(16979361933/2500000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(410456427/2000000000000 : ℚ),(256535267/1250000000000 : ℚ)⟩, ⟨(927965267/250000000000 : ℚ),(37118610681/10000000000000 : ℚ)⟩, ⟨(597547193889/1000000000000 : ℚ),(5975471938891/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-874647298183/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (12643750996029/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1497651026317/716250000000000 : ℚ), (12838578552003/7422500000000000 : ℚ), (-544674273093593/540000000000000 : ℚ)]
          pairSlope := ![(-1875401880847/89531250000000 : ℚ), (33791275282479/1855625000000000 : ℚ), (16474275964433/8437500000000 : ℚ)]
          pairLower := ![(-97/688 : ℚ), (-11/174 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(185/2752 : ℚ), (23/176 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25724920533/10000000000000 : ℚ),(12862460267/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234143536963/10000000000000 : ℚ),(58535884241/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10088460431/2000000000000 : ℚ),(12610575539/2500000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3414152463/5000000000000 : ℚ),(6828304927/10000000000000 : ℚ)⟩, ⟨(4109424011/1000000000000 : ℚ),(41094240111/10000000000000 : ℚ)⟩, ⟨(3607893711937/5000000000000 : ℚ),(57726299391/80000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-64499398801/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (4612628188289/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2155183772719/1146000000000000 : ℚ), (11503318972557/7422500000000000 : ℚ), (-111073601854129/108000000000000 : ℚ)]
          pairSlope := ![(-342017585147/17906250000000 : ℚ), (30700463975577/1855625000000000 : ℚ), (16621438628039/8437500000000 : ℚ)]
          pairLower := ![(-97/688 : ℚ), (-11/174 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(185/2752 : ℚ), (23/176 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2303549957/1000000000000 : ℚ),(23035499571/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209664917649/10000000000000 : ℚ),(4193298353/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22867783317/5000000000000 : ℚ),(9147113327/2000000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5966079989/10000000000000 : ℚ),(596607999/1000000000000 : ℚ)⟩, ⟨(927965267/250000000000 : ℚ),(37118610681/10000000000000 : ℚ)⟩, ⟨(1434463000231/2000000000000 : ℚ),(1793078750289/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-421670000689/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (7986772791819/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(283412488268993/131590000000000000 : ℚ), (517374737771/320000000000000 : ℚ), (-492630582839611/707500000000000 : ℚ)]
          pairSlope := ![(-59673026679321/2056093750000000 : ℚ), (719582158013/80000000000000 : ℚ), (17189701950253/11054687500000 : ℚ)]
          pairLower := ![(-109/696 : ℚ), (-13/172 : ℚ), (9/14 : ℚ)]
          pairUpper := ![(41/704 : ℚ), (19/172 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6201029421/5000000000000 : ℚ),(12402058843/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18487899981/1250000000000 : ℚ),(147903199849/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6698947859/1000000000000 : ℚ),(66989478591/10000000000000 : ℚ)⟩, ⟨(585598913/625000000000 : ℚ),(9369582609/10000000000000 : ℚ)⟩, ⟨(3033256096507/10000000000000 : ℚ),(758314024127/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(4635218737/10000000000000 : ℚ),(2317609369/5000000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-153390207233/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (22996728007/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(16022842309027/8224375000000000 : ℚ), (460414116597/320000000000000 : ℚ), (-1995774452675473/2830000000000000 : ℚ)]
          pairSlope := ![(-27292547717523/1028046875000000 : ℚ), (130262108007/16000000000000 : ℚ), (8614588124737/5527343750000 : ℚ)]
          pairLower := ![(-109/696 : ℚ), (-13/172 : ℚ), (9/14 : ℚ)]
          pairUpper := ![(41/704 : ℚ), (19/172 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2739110843/2500000000000 : ℚ),(10956443373/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8166451707/625000000000 : ℚ),(130663227313/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(61058686911/10000000000000 : ℚ),(954041983/156250000000 : ℚ)⟩, ⟨(1646914243/2000000000000 : ℚ),(514660701/625000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4020969633/10000000000000 : ℚ),(2010484817/5000000000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-762977942303/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (11601808428501/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(78779335952869/33020000000000000 : ℚ), (517374737771/320000000000000 : ℚ), (-1116529893925181/1210000000000000 : ℚ)]
          pairSlope := ![(-15070926994431/1031875000000000 : ℚ), (719582158013/80000000000000 : ℚ), (17478206185307/9453125000000 : ℚ)]
          pairLower := ![(-371/2784 : ℚ), (-13/172 : ℚ), (41/56 : ℚ)]
          pairUpper := ![(29/352 : ℚ), (19/172 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22440527713/10000000000000 : ℚ),(11220263857/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214848304231/10000000000000 : ℚ),(26856038029/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8664282979/2000000000000 : ℚ),(2707588431/625000000000 : ℚ)⟩, ⟨(585598913/625000000000 : ℚ),(9369582609/10000000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(11825224729/10000000000000 : ℚ),(1182522473/1000000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-56122389531/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (4221819561157/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(70709165491499/33020000000000000 : ℚ), (460414116597/320000000000000 : ℚ), (-142077902789879/151250000000000 : ℚ)]
          pairSlope := ![(-13747758140457/1031875000000000 : ℚ), (130262108007/16000000000000 : ℚ), (4401637986627/2363281250000 : ℚ)]
          pairLower := ![(-371/2784 : ℚ), (-13/172 : ℚ), (41/56 : ℚ)]
          pairUpper := ![(29/352 : ℚ), (19/172 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4008742109/2000000000000 : ℚ),(10021855273/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191900889143/10000000000000 : ℚ),(23987611143/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39168583539/10000000000000 : ℚ),(1958429177/500000000000 : ℚ)⟩, ⟨(1646914243/2000000000000 : ℚ),(514660701/625000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(10437636537/10000000000000 : ℚ),(5218818269/5000000000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cellData) reserveBounds (by decide +kernel)

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![31/32,1,-1/16,3/4] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,0,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![31/32,1,-1/16,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,0,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![31/32,1,-1/16,3/4] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart045
end

section
namespace HlawkaHalfFarEta12CoverPart057
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (1/8 : ℚ)) 0 (7/8 : ℚ)) 2 (5/16 : ℚ)) 0 (15/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (31/32 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (31/32 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (13/32 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (13/32 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-41990489658303/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (28941000924753/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-46329949964899/405625000000000 : ℚ), (-918799535225539/4330000000000000 : ℚ), (-31074327533241/42812500000000 : ℚ)]
          pairSlope := ![(5110210612739/10140625000000 : ℚ), (24879317924241/33828125000000 : ℚ), (17068161166007/10703125000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (289/696 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(2369/5504 : ℚ), (181/352 : ℚ), (725/896 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1235014401713/10000000000000 : ℚ),(617507200857/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2679722307847/10000000000000 : ℚ),(334965288481/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(256704761637/2500000000000 : ℚ),(1026819046549/10000000000000 : ℚ)⟩, ⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(1411305390487/2500000000000 : ℚ),(5645221561949/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-16633328672293/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (56714170433437/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-72628599633827/649000000000000 : ℚ), (-6372148590484627/30310000000000000 : ℚ), (-1007871027824439/1370000000000000 : ℚ)]
          pairSlope := ![(12389827227259/25351562500000 : ℚ), (170751750497427/236796875000000 : ℚ), (4279946119281/2675781250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (289/696 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(2369/5504 : ℚ), (181/352 : ℚ), (725/896 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(594047452581/5000000000000 : ℚ),(1188094905163/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2577916837883/10000000000000 : ℚ),(644479209471/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7875501791/80000000000 : ℚ),(246109430969/2500000000000 : ℚ)⟩, ⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(1396440706763/2500000000000 : ℚ),(5585762827053/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-9440978053181/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (155772732039111/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-44115345411671/325000000000000 : ℚ), (-918799535225539/4330000000000000 : ℚ), (-123224349664751/130000000000000 : ℚ)]
          pairSlope := ![(5691404352121/10156250000000 : ℚ), (24879317924241/33828125000000 : ℚ), (1908894319003/1015625000000 : ℚ)]
          pairLower := ![(463/1376 : ℚ), (289/696 : ℚ), (95/128 : ℚ)]
          pairUpper := ![(1251/2752 : ℚ), (181/352 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(694189562733/5000000000000 : ℚ),(1388379125467/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1442340111473/5000000000000 : ℚ),(2884680222947/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(528200617051/10000000000000 : ℚ),(132050154263/2500000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(594995910393/5000000000000 : ℚ),(1189991820787/10000000000000 : ℚ)⟩, ⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(3462554449489/5000000000000 : ℚ),(6925108898979/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-18739440968119/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (2447376970907/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-21679253403001/162500000000000 : ℚ), (-6372148590484627/30310000000000000 : ℚ), (-94126978345963/97500000000000 : ℚ)]
          pairSlope := ![(5536610531737/10156250000000 : ℚ), (170751750497427/236796875000000 : ℚ), (2885735241781/1523437500000 : ℚ)]
          pairLower := ![(463/1376 : ℚ), (289/696 : ℚ), (95/128 : ℚ)]
          pairUpper := ![(1251/2752 : ℚ), (181/352 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1338531497721/10000000000000 : ℚ),(669265748861/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(695277548553/2500000000000 : ℚ),(2781110194213/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(500203852261/10000000000000 : ℚ),(250101926131/5000000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(285998943639/2500000000000 : ℚ),(1143995774557/10000000000000 : ℚ)⟩, ⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-7990804632119/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (140245708906269/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-979793367433/8500000000000 : ℚ), (-26175111307753/130000000000000 : ℚ), (-1890617152015033/3050000000000000 : ℚ)]
          pairSlope := ![(6737553005447/13281250000000 : ℚ), (2889252725851/4062500000000 : ℚ), (2158110764859/1489257812500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (281/688 : ℚ), (17/28 : ℚ)]
          pairUpper := ![(305/704 : ℚ), (173/344 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1175118328251/10000000000000 : ℚ),(293779582063/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2597142757523/10000000000000 : ℚ),(649285689381/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(222822113459/2500000000000 : ℚ),(891288453837/10000000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(52255666443/500000000000 : ℚ),(1045113328861/10000000000000 : ℚ)⟩, ⟨(781603846203/5000000000000 : ℚ),(1563207692407/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-15812077145463/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (54915860346809/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1920323654501/17000000000000 : ℚ), (-518152582131/2600000000000 : ℚ), (-1910866593042747/3050000000000000 : ℚ)]
          pairSlope := ![(1307103513793/2656250000000 : ℚ), (2829970927211/4062500000000 : ℚ), (4317368634467/2978515625000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (281/688 : ℚ), (17/28 : ℚ)]
          pairUpper := ![(305/704 : ℚ), (173/344 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1129434081817/10000000000000 : ℚ),(564717040909/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2496175470309/10000000000000 : ℚ),(249617547031/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(852264059947/10000000000000 : ℚ),(213066014987/2500000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(62644040679/625000000000 : ℚ),(200460930173/2000000000000 : ℚ)⟩, ⟨(1510396833717/10000000000000 : ℚ),(755198416859/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-45631276975753/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (152482687348491/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-415646442562649/2990000000000000 : ℚ), (-26175111307753/130000000000000 : ℚ), (-56110859102207/65500000000000 : ℚ)]
          pairSlope := ![(5320185821181/9343750000000 : ℚ), (2889252725851/4062500000000 : ℚ), (3616726581097/2046875000000 : ℚ)]
          pairLower := ![(1883/5568 : ℚ), (281/688 : ℚ), (79/112 : ℚ)]
          pairUpper := ![(81/176 : ℚ), (173/344 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(671048190819/5000000000000 : ℚ),(1342096381639/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352969183677/1250000000000 : ℚ),(2823753469417/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(535436474203/10000000000000 : ℚ),(133859118551/2500000000000 : ℚ)⟩, ⟨(222822113459/2500000000000 : ℚ),(891288453837/10000000000000 : ℚ)⟩, ⟨(3896767417619/10000000000000 : ℚ),(194838370881/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(153792572291/1250000000000 : ℚ),(1230340578329/10000000000000 : ℚ)⟩, ⟨(781603846203/5000000000000 : ℚ),(1563207692407/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-18103376663831/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (59854568567079/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2554414016212967/18687500000000000 : ℚ), (-518152582131/2600000000000 : ℚ), (-114088598636301/131000000000000 : ℚ)]
          pairSlope := ![(323624663798601/583984375000000 : ℚ), (2829970927211/4062500000000 : ℚ), (1137036674697/639648437500 : ℚ)]
          pairLower := ![(1883/5568 : ℚ), (281/688 : ℚ), (79/112 : ℚ)]
          pairUpper := ![(81/176 : ℚ), (173/344 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1293098333129/10000000000000 : ℚ),(129309833313/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1360331103797/5000000000000 : ℚ),(544132441519/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(507183956057/10000000000000 : ℚ),(253591978029/5000000000000 : ℚ)⟩, ⟨(852264059947/10000000000000 : ℚ),(213066014987/2500000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1183515541843/10000000000000 : ℚ),(295878885461/2500000000000 : ℚ)⟩, ⟨(1510396833717/10000000000000 : ℚ),(755198416859/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 0 (61/64 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-65024228095307/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (190574810642133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-164542731890787/785000000000000 : ℚ), (-4587759901966099/14005000000000000 : ℚ), (-255030162479901/305000000000000 : ℚ)]
            pairSlope := ![(17961925884961/24531250000000 : ℚ), (421566385677503/437656250000000 : ℚ), (8285973238921/4765625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1381/2768 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(179/344 : ℚ), (13/22 : ℚ), (47/56 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1912477296919/10000000000000 : ℚ),(47811932423/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3529163160039/10000000000000 : ℚ),(88229079001/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(305988071313/2000000000000 : ℚ),(764970178283/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1713939108969/10000000000000 : ℚ),(171393910897/1000000000000 : ℚ)⟩, ⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(6230982672013/10000000000000 : ℚ),(3115491336007/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-25966926673923/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (75299249123549/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-325998577587171/1570000000000000 : ℚ), (-9163212824419701/28010000000000000 : ℚ), (-129575203104123/152500000000000 : ℚ)]
            pairSlope := ![(35219151636451/49062500000000 : ℚ), (1666381031854847/1750625000000000 : ℚ), (16663642077299/9531250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1381/2768 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(179/344 : ℚ), (13/22 : ℚ), (47/56 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1854780476707/10000000000000 : ℚ),(463695119177/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3422693141979/10000000000000 : ℚ),(171134657099/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1477664637457/10000000000000 : ℚ),(738832318729/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(414715365703/2500000000000 : ℚ),(1658861462813/10000000000000 : ℚ)⟩, ⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(6176636379739/10000000000000 : ℚ),(308831818987/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-70885695624303/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (201217688780787/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3918361209323881/16592500000000000 : ℚ), (-4587759901966099/14005000000000000 : ℚ), (-53814424384423/51750000000000 : ℚ)]
            pairSlope := ![(65402162360043/82962500000000 : ℚ), (421566385677503/437656250000000 : ℚ), (16086509282767/8085937500000 : ℚ)]
            pairLower := ![(581/1360 : ℚ), (1381/2768 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(93/172 : ℚ), (13/22 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2084873400713/10000000000000 : ℚ),(1042436700357/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186312674797/500000000000 : ℚ),(3726253495941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1006283855017/10000000000000 : ℚ),(503141927509/5000000000000 : ℚ)⟩, ⟨(305988071313/2000000000000 : ℚ),(764970178283/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1900978278547/10000000000000 : ℚ),(475244569637/2500000000000 : ℚ)⟩, ⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(7363958609239/10000000000000 : ℚ),(184098965231/250000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-5670587869273/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (79631600005529/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1945029422637493/8296250000000000 : ℚ), (-9163212824419701/28010000000000000 : ℚ), (-549012916435579/517500000000000 : ℚ)]
            pairSlope := ![(80321660394897/103703125000000 : ℚ), (1666381031854847/1750625000000000 : ℚ), (3247805710289/1617187500000 : ℚ)]
            pairLower := ![(581/1360 : ℚ), (1381/2768 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(93/172 : ℚ), (13/22 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(202520995331/1000000000000 : ℚ),(2025209953311/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3619618182069/10000000000000 : ℚ),(361961818207/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(964389261951/10000000000000 : ℚ),(7534291109/78125000000 : ℚ)⟩, ⟨(1477664637457/10000000000000 : ℚ),(738832318729/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1843422481047/10000000000000 : ℚ),(230427810131/1250000000000 : ℚ)⟩, ⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(7322349221611/10000000000000 : ℚ),(1830587305403/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-63649307273439/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (188027587744587/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1311299845827119/6270000000000000 : ℚ), (-2210328281544589/6910000000000000 : ℚ), (-41400394177203/50000000000000 : ℚ)]
            pairSlope := ![(143239983233927/195937500000000 : ℚ), (409758473500761/431875000000000 : ℚ), (6746466990027/3906250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (689/1392 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(719/1384 : ℚ), (103/176 : ℚ), (5/6 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1872038449217/10000000000000 : ℚ),(936019224609/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87049809141/250000000000 : ℚ),(3481992365641/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(853238738707/5000000000000 : ℚ),(341295495483/2000000000000 : ℚ)⟩, ⟨(2353836557503/10000000000000 : ℚ),(36778696211/156250000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-1016312199687/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (14852680487271/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-324734930054021/1567500000000000 : ℚ), (-2206383381781193/6910000000000000 : ℚ), (-42061025874573/50000000000000 : ℚ)]
            pairSlope := ![(8776449440087/12246093750000 : ℚ), (8094916099941/8637500000000 : ℚ), (423900043677/244140625000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (689/1392 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(719/1384 : ℚ), (103/176 : ℚ), (5/6 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72593728549/400000000000 : ℚ),(907421606863/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(843902300413/2500000000000 : ℚ),(3375609201653/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1651506170659/10000000000000 : ℚ),(82575308533/500000000000 : ℚ)⟩, ⟨(1145809808913/5000000000000 : ℚ),(2291619617827/10000000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-13863667857543/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (198404795702331/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6267421983383129/26674500000000000 : ℚ), (-2210328281544589/6910000000000000 : ℚ), (-531249342972821/514000000000000 : ℚ)]
            pairSlope := ![(6548810006174921/8335781250000000 : ℚ), (409758473500761/431875000000000 : ℚ), (2486293580079/1254882812500 : ℚ)]
            pairLower := ![(1175/2752 : ℚ), (689/1392 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(373/692 : ℚ), (103/176 : ℚ), (8/9 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2038774684931/10000000000000 : ℚ),(509693671233/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229635180211/625000000000 : ℚ),(3674162883377/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(251183720401/2500000000000 : ℚ),(200946976321/2000000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1885069604843/10000000000000 : ℚ),(471267401211/2500000000000 : ℚ)⟩, ⟨(2353836557503/10000000000000 : ℚ),(36778696211/156250000000 : ℚ)⟩, ⟨(3637962296203/5000000000000 : ℚ),(7275924592407/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-5542909719919/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (15697179459423/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-124430529021938687/533490000000000000 : ℚ), (-2206383381781193/6910000000000000 : ℚ), (-169348028126527/160625000000000 : ℚ)]
            pairSlope := ![(1286699580027923/1667156250000000 : ℚ), (8094916099941/8637500000000 : ℚ), (20076421437279/10039062500000 : ℚ)]
            pairLower := ![(1175/2752 : ℚ), (689/1392 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(373/692 : ℚ), (103/176 : ℚ), (8/9 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395922122851/2000000000000 : ℚ),(123725663391/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(445942598279/1250000000000 : ℚ),(3567540786233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(962877308011/10000000000000 : ℚ),(240719327003/2500000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(456927752199/2500000000000 : ℚ),(1827711008797/10000000000000 : ℚ)⟩, ⟨(1145809808913/5000000000000 : ℚ),(2291619617827/10000000000000 : ℚ)⟩, ⟨(7233201493007/10000000000000 : ℚ),(452075093313/625000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-12410124544161/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (185040041739561/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21621424097393/102500000000000 : ℚ), (-198137061500429/635000000000000 : ℚ), (-125209827020113/170000000000000 : ℚ)]
          pairSlope := ![(1177925239557/1601562500000 : ℚ), (37085126535063/39687500000000 : ℚ), (17096505475413/10625000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (673/1376 : ℚ), (37/56 : ℚ)]
          pairUpper := ![(23/44 : ℚ), (25/43 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456254578829/2500000000000 : ℚ),(1825018315317/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3426667439621/10000000000000 : ℚ),(1713333719811/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(362502420301/2500000000000 : ℚ),(290001936241/2000000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1735173597211/10000000000000 : ℚ),(433793399303/2500000000000 : ℚ)⟩, ⟨(462490896869/2000000000000 : ℚ),(1156227242173/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-24757969660883/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (73049021383701/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-42842803284341/205000000000000 : ℚ), (-24711818391233/79375000000000 : ℚ), (-7933899443833/10625000000000 : ℚ)]
          pairSlope := ![(4619918268603/6406250000000 : ℚ), (7323053492843/7937500000000 : ℚ), (17152679365717/10625000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (673/1376 : ℚ), (37/56 : ℚ)]
          pairUpper := ![(23/44 : ℚ), (25/43 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1768426404347/10000000000000 : ℚ),(442106601087/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664082012579/2000000000000 : ℚ),(207525628931/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(139907415313/1000000000000 : ℚ),(1399074153131/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1679796564501/10000000000000 : ℚ),(839898282251/5000000000000 : ℚ)⟩, ⟨(450118400227/2000000000000 : ℚ),(140662000071/625000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-68371349328849/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (39338767991187/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17197673811493007/71675000000000000 : ℚ), (-198137061500429/635000000000000 : ℚ), (-277502139015947/290000000000000 : ℚ)]
          pairSlope := ![(446144685335019/559960937500000 : ℚ), (37085126535063/39687500000000 : ℚ), (214160761857/113281250000 : ℚ)]
          pairLower := ![(4771/11136 : ℚ), (673/1376 : ℚ), (167/224 : ℚ)]
          pairUpper := ![(6/11 : ℚ), (25/43 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1005461019541/5000000000000 : ℚ),(2010922039083/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1821239258851/5000000000000 : ℚ),(3642478517703/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1014090057103/10000000000000 : ℚ),(63380628569/625000000000 : ℚ)⟩, ⟨(362502420301/2500000000000 : ℚ),(290001936241/2000000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩, ⟨(462490896869/2000000000000 : ℚ),(1156227242173/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-27328964801471/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (77789251321573/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3415751866707389/14335000000000000 : ℚ), (-24711818391233/79375000000000 : ℚ), (-141340723053039/145000000000000 : ℚ)]
          pairSlope := ![(17539052529867/22398437500000 : ℚ), (7323053492843/7937500000000 : ℚ), (4317444539177/2265625000000 : ℚ)]
          pairLower := ![(4771/11136 : ℚ), (673/1376 : ℚ), (167/224 : ℚ)]
          pairUpper := ![(6/11 : ℚ), (25/43 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1952068914389/10000000000000 : ℚ),(195206891439/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3535875060071/10000000000000 : ℚ),(441984382509/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(194401911079/2000000000000 : ℚ),(243002388849/2500000000000 : ℚ)⟩, ⟨(139907415313/1000000000000 : ℚ),(1399074153131/10000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩, ⟨(450118400227/2000000000000 : ℚ),(140662000071/625000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (1/2 : ℚ)

private def cell010LeftUpper : Fin 4 → ℚ := Function.update cell01LeftUpper 2 (13/32 : ℚ)
private def cell010RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (13/32 : ℚ)

private def cell0100Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-53065715891833/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (167684779529433/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6997378757030817/44402500000000000 : ℚ), (-315825021903501/1472750000000000 : ℚ), (-3611984861134423/2960000000000000 : ℚ)]
          pairSlope := ![(85149160364003/138757812500000 : ℚ), (54480106822757/73637500000000 : ℚ), (10163177793587/4625000000000 : ℚ)]
          pairLower := ![(31/86 : ℚ), (293/700 : ℚ), (1389/1664 : ℚ)]
          pairUpper := ![(5161/10880 : ℚ), (181/352 : ℚ), (839/896 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(780378174879/5000000000000 : ℚ),(1560756349759/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3105273694989/10000000000000 : ℚ),(310527369499/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(636107849851/10000000000000 : ℚ),(159026962463/2500000000000 : ℚ)⟩, ⟨(952308952143/10000000000000 : ℚ),(59519309509/625000000000 : ℚ)⟩, ⟨(1535048504529/2500000000000 : ℚ),(6140194018117/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1335006566929/10000000000000 : ℚ),(133500656693/1000000000000 : ℚ)⟩, ⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(1046732433407/1250000000000 : ℚ),(8373859467257/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-4222356543431/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (66006138525239/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-41374656863342957/266415000000000000 : ℚ), (-12518439266058849/58910000000000000 : ℚ), (-14782956619728247/11840000000000000 : ℚ)]
          pairSlope := ![(124575623856521/208136718750000 : ℚ), (26712050679853/36818750000000 : ℚ), (205787279555767/92500000000000 : ℚ)]
          pairLower := ![(31/86 : ℚ), (293/700 : ℚ), (1389/1664 : ℚ)]
          pairUpper := ![(5161/10880 : ℚ), (181/352 : ℚ), (839/896 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301596895959/2000000000000 : ℚ),(376996119949/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1500139511937/5000000000000 : ℚ),(24002232191/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(604468838561/10000000000000 : ℚ),(302234419281/5000000000000 : ℚ)⟩, ⟨(227932552833/2500000000000 : ℚ),(911730211333/10000000000000 : ℚ)⟩, ⟨(608498539803/1000000000000 : ℚ),(6084985398031/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(51445647957/400000000000 : ℚ),(643070599463/5000000000000 : ℚ)⟩, ⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(8346384074467/10000000000000 : ℚ),(2086596018617/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-58906601872559/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (179080093294677/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-753096865743309/4115937500000000 : ℚ), (-315825021903501/1472750000000000 : ℚ), (-147855339453/97656250000 : ℚ)]
          pairSlope := ![(553858459723313/823187500000000 : ℚ), (54480106822757/73637500000000 : ℚ), (245511589453/97656250000 : ℚ)]
          pairLower := ![(529/1376 : ℚ), (293/700 : ℚ), (3053/3328 : ℚ)]
          pairUpper := ![(169/340 : ℚ), (181/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1732547113897/10000000000000 : ℚ),(866273556949/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132651920959/400000000000 : ℚ),(414537252997/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(189234602229/2500000000000 : ℚ),(756938408917/10000000000000 : ℚ)⟩, ⟨(952308952143/10000000000000 : ℚ),(59519309509/625000000000 : ℚ)⟩, ⟨(7922594243089/10000000000000 : ℚ),(792259424309/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1514610720439/10000000000000 : ℚ),(37865268011/250000000000 : ℚ)⟩, ⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-23480895953841/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (14125629262591/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11906837224691829/65855000000000000 : ℚ), (-12518439266058849/58910000000000000 : ℚ), (-16707275073/10742187500 : ℚ)]
          pairSlope := ![(541653633151271/823187500000000 : ℚ), (26712050679853/36818750000000 : ℚ), (27449462573/10742187500 : ℚ)]
          pairLower := ![(529/1376 : ℚ), (293/700 : ℚ), (3053/3328 : ℚ)]
          pairUpper := ![(169/340 : ℚ), (181/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(419301713461/2500000000000 : ℚ),(335441370769/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(401296285869/1250000000000 : ℚ),(3210370286953/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(180402442629/2500000000000 : ℚ),(721609770517/10000000000000 : ℚ)⟩, ⟨(227932552833/2500000000000 : ℚ),(911730211333/10000000000000 : ℚ)⟩, ⟨(7888502878999/10000000000000 : ℚ),(7888502879/10000000000 : ℚ)⟩]
          upperPowers := ![⟨(1462586012857/10000000000000 : ℚ),(731293006429/5000000000000 : ℚ)⟩, ⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-52553663084917/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (166664173053969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17827326176532891/110995000000000000 : ℚ), (-67929673571109/325000000000000 : ℚ), (-2210437631673427/1845000000000000 : ℚ)]
          pairSlope := ![(2694074879930963/4335742187500000 : ℚ), (59134180057089/81250000000000 : ℚ), (1565680622723/720703125000 : ℚ)]
          pairLower := ![(2005/5536 : ℚ), (289/696 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(2635/5504 : ℚ), (59/116 : ℚ), (3337/3584 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(386423993271/2500000000000 : ℚ),(309139194617/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3086373575073/10000000000000 : ℚ),(1543186787537/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(644287043533/10000000000000 : ℚ),(322143521767/5000000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1368598074567/10000000000000 : ℚ),(171074759321/1250000000000 : ℚ)⟩, ⟨(1611624498467/10000000000000 : ℚ),(402906124617/2500000000000 : ℚ)⟩, ⟨(8246471365403/10000000000000 : ℚ),(2061617841351/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-20904312561241/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (65592615993289/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17574903932268829/110995000000000000 : ℚ), (-134562461798221/650000000000000 : ℚ), (-4521862231568447/3690000000000000 : ℚ)]
          pairSlope := ![(2628659853288139/4335742187500000 : ℚ), (7244968562901/10156250000000 : ℚ), (7922948115481/3603515625000 : ℚ)]
          pairLower := ![(2005/5536 : ℚ), (289/696 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(2635/5504 : ℚ), (59/116 : ℚ), (3337/3584 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46661411967/312500000000 : ℚ),(298633036589/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2981482545149/10000000000000 : ℚ),(59629650903/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(612386083313/10000000000000 : ℚ),(306193041657/5000000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(263822013183/2000000000000 : ℚ),(329777516479/2500000000000 : ℚ)⟩, ⟨(31161155769/200000000000 : ℚ),(1558057788451/10000000000000 : ℚ)⟩, ⟨(4108540476527/5000000000000 : ℚ),(1643416190611/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-58723940411653/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (178730256814749/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-103510715538274881/551770000000000000 : ℚ), (-67929673571109/325000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
          pairSlope := ![(589584142661509/862140625000000 : ℚ), (59134180057089/81250000000000 : ℚ), (2154241993759/859375000000 : ℚ)]
          pairLower := ![(4285/11072 : ℚ), (289/696 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(173/344 : ℚ), (59/116 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(431793679497/2500000000000 : ℚ),(1727174717989/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3309819570643/10000000000000 : ℚ),(827454892661/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(96331170137/1250000000000 : ℚ),(770649361097/10000000000000 : ℚ)⟩, ⟨(46596063971/500000000000 : ℚ),(931921279421/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(781603846203/5000000000000 : ℚ),(1563207692407/10000000000000 : ℚ)⟩, ⟨(1611624498467/10000000000000 : ℚ),(402906124617/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-23406738626723/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (70486118881409/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-10233359015708613/55177000000000000 : ℚ), (-134562461798221/650000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
          pairSlope := ![(5768734478901157/8621406250000000 : ℚ), (7244968562901/10156250000000 : ℚ), (1094706239007/429687500000 : ℚ)]
          pairLower := ![(4285/11072 : ℚ), (289/696 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(173/344 : ℚ), (59/116 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1671909901907/10000000000000 : ℚ),(417977475477/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3203914494609/10000000000000 : ℚ),(320391449461/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(367462533077/5000000000000 : ℚ),(146985013231/2000000000000 : ℚ)⟩, ⟨(445926891333/5000000000000 : ℚ),(891853782667/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1510396833717/10000000000000 : ℚ),(755198416859/5000000000000 : ℚ)⟩, ⟨(31161155769/200000000000 : ℚ),(1558057788451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell010LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0100Data) reserveBounds (by decide +kernel)

private def cell0101Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 0 (61/64 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-77393129156563/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (212658439899141/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-779007735764447/2970000000000000 : ℚ), (-4461358254441331/13465000000000000 : ℚ), (-3598749470869189/2794000000000000 : ℚ)]
            pairSlope := ![(7803588235649/9281250000000 : ℚ), (1631928014312123/1683125000000000 : ℚ), (123960853894437/54570312500000 : ℚ)]
            pairLower := ![(1219/2720 : ℚ), (1405/2792 : ℚ), (1981/2304 : ℚ)]
            pairUpper := ![(379/680 : ℚ), (13/22 : ℚ), (53/56 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2276268504603/10000000000000 : ℚ),(569067126151/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3938119257391/10000000000000 : ℚ),(246132453587/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(572590276343/5000000000000 : ℚ),(1145180552687/10000000000000 : ℚ)⟩, ⟨(313173101571/2000000000000 : ℚ),(97866594241/625000000000 : ℚ)⟩, ⟨(6650976328303/10000000000000 : ℚ),(415686020519/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(25790621961/125000000000 : ℚ),(2063249756881/10000000000000 : ℚ)⟩, ⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(4309304464901/5000000000000 : ℚ),(8618608929803/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-31006179457691/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (16859250804649/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-70440981300007/270000000000000 : ℚ), (-8912482648237149/26930000000000000 : ℚ), (-18428998615868739/13970000000000000 : ℚ)]
            pairSlope := ![(349150599809/421875000000 : ℚ), (129038342825557/134650000000000 : ℚ), (125620672425507/54570312500000 : ℚ)]
            pairLower := ![(1219/2720 : ℚ), (1405/2792 : ℚ), (1981/2304 : ℚ)]
            pairUpper := ![(379/680 : ℚ), (13/22 : ℚ), (53/56 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2214727104119/10000000000000 : ℚ),(55368177603/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3831647910147/10000000000000 : ℚ),(957911977537/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(550067148767/5000000000000 : ℚ),(220026859507/2000000000000 : ℚ)⟩, ⟨(1513012455631/10000000000000 : ℚ),(94563278477/625000000000 : ℚ)⟩, ⟨(6600935698091/10000000000000 : ℚ),(1650233924523/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1001909101461/5000000000000 : ℚ),(2003818202923/10000000000000 : ℚ)⟩, ⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(214872865637/250000000000 : ℚ),(8594914625481/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-16739064489901/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (223403134905657/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-106529938551253/365000000000000 : ℚ), (-4461358254441331/13465000000000000 : ℚ), (-9726438842099/6308593750000 : ℚ)]
            pairSlope := ![(8197209873377/9125000000000 : ℚ), (1631928014312123/1683125000000000 : ℚ), (16035032592099/6308593750000 : ℚ)]
            pairLower := ![(319/680 : ℚ), (1405/2792 : ℚ), (4285/4608 : ℚ)]
            pairUpper := ![(49/85 : ℚ), (13/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1230813565433/5000000000000 : ℚ),(2461627130867/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(827419018169/2000000000000 : ℚ),(2068547545423/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1295569692563/10000000000000 : ℚ),(323892423141/2500000000000 : ℚ)⟩, ⟨(313173101571/2000000000000 : ℚ),(97866594241/625000000000 : ℚ)⟩, ⟨(2054582427997/2500000000000 : ℚ),(8218329711989/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(90397892989/400000000000 : ℚ),(1129973662363/5000000000000 : ℚ)⟩, ⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-6715937402249/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (3547353866617/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-212336448338319/730000000000000 : ℚ), (-8912482648237149/26930000000000000 : ℚ), (-32877352994/20751953125 : ℚ)]
            pairSlope := ![(16168687168757/18250000000000 : ℚ), (129038342825557/134650000000000 : ℚ), (53629306119/20751953125 : ℚ)]
            pairLower := ![(319/680 : ℚ), (1405/2792 : ℚ), (4285/4608 : ℚ)]
            pairUpper := ![(49/85 : ℚ), (13/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239854907223/1000000000000 : ℚ),(2398549072231/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4031083939337/10000000000000 : ℚ),(2015541969669/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1247454943659/10000000000000 : ℚ),(62372747183/500000000000 : ℚ)⟩, ⟨(1513012455631/10000000000000 : ℚ),(94563278477/625000000000 : ℚ)⟩, ⟨(1637704243107/2000000000000 : ℚ),(511782575971/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(27481927361/125000000000 : ℚ),(2198554188881/10000000000000 : ℚ)⟩, ⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-75523158587779/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (209408609496033/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8317509418314769/31882500000000000 : ℚ), (-542145094913971/1681875000000000 : ℚ), (-4175269670429559/3263750000000000 : ℚ)]
            pairSlope := ![(13355600380344103/15941250000000000 : ℚ), (4007122636979/4204687500000 : ℚ), (115350128797293/50996093750000 : ℚ)]
            pairLower := ![(77/172 : ℚ), (697/1400 : ℚ), (2853/3328 : ℚ)]
            pairUpper := ![(1525/2744 : ℚ), (103/176 : ℚ), (17/18 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2221269370227/10000000000000 : ℚ),(555317342557/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3877937212889/10000000000000 : ℚ),(387793721289/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(228364265817/2000000000000 : ℚ),(570910664543/5000000000000 : ℚ)⟩, ⟨(1521187697871/10000000000000 : ℚ),(95074231117/625000000000 : ℚ)⟩, ⟨(6598114167653/10000000000000 : ℚ),(3299057083827/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(127959197077/625000000000 : ℚ),(2047347153233/10000000000000 : ℚ)⟩, ⟨(2353836557503/10000000000000 : ℚ),(36778696211/156250000000 : ℚ)⟩, ⟨(8569911241111/10000000000000 : ℚ),(1071238905139/1250000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-30243307587399/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (82970455964473/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-827226212670769/3188250000000000 : ℚ), (-8659979698729643/26910000000000000 : ℚ), (-2137865087481287/1631875000000000 : ℚ)]
            pairSlope := ![(13144917158979277/15941250000000000 : ℚ), (15834369805177/16818750000000 : ℚ), (46752040258209/20398437500000 : ℚ)]
            pairLower := ![(77/172 : ℚ), (697/1400 : ℚ), (2853/3328 : ℚ)]
            pairUpper := ![(1525/2744 : ℚ), (103/176 : ℚ), (17/18 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2160236256241/10000000000000 : ℚ),(1080118128121/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3771384362021/10000000000000 : ℚ),(1885692181011/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1096847539181/10000000000000 : ℚ),(548423769591/5000000000000 : ℚ)⟩, ⟨(734527476311/5000000000000 : ℚ),(1469054952623/10000000000000 : ℚ)⟩, ⟨(3273751820511/5000000000000 : ℚ),(6547503641023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(994044393327/5000000000000 : ℚ),(397617757331/2000000000000 : ℚ)⟩, ⟨(1145809808913/5000000000000 : ℚ),(2291619617827/10000000000000 : ℚ)⟩, ⟨(8545454079407/10000000000000 : ℚ),(534090879963/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-81666513293723/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (219977970648777/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-28982885097343523/100017000000000000 : ℚ), (-542145094913971/1681875000000000 : ℚ), (-75144594507/48828125000 : ℚ)]
            pairSlope := ![(1746618050603993/1953457031250000 : ℚ), (4007122636979/4204687500000 : ℚ), (123972719507/48828125000 : ℚ)]
            pairLower := ![(1289/2752 : ℚ), (697/1400 : ℚ), (6181/6656 : ℚ)]
            pairUpper := ![(197/343 : ℚ), (103/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2401956273343/10000000000000 : ℚ),(37530566771/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6517865797/16000000000 : ℚ),(2036833061563/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(258025193669/2000000000000 : ℚ),(645062984173/5000000000000 : ℚ)⟩, ⟨(1521187697871/10000000000000 : ℚ),(95074231117/625000000000 : ℚ)⟩, ⟨(8188091022589/10000000000000 : ℚ),(818809102259/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2237508462401/10000000000000 : ℚ),(1118754231201/5000000000000 : ℚ)⟩, ⟨(2353836557503/10000000000000 : ℚ),(36778696211/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-32750815309923/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (87284493384891/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-144402500988809269/500085000000000000 : ℚ), (-8659979698729643/26910000000000000 : ℚ), (-2934159453893/1855468750000 : ℚ)]
            pairSlope := ![(13778606789545549/15627656250000000 : ℚ), (15834369805177/16818750000000 : ℚ), (4789628203893/1855468750000 : ℚ)]
            pairLower := ![(1289/2752 : ℚ), (697/1400 : ℚ), (6181/6656 : ℚ)]
            pairUpper := ![(197/343 : ℚ), (103/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2339343950707/10000000000000 : ℚ),(584835987677/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99186924301/250000000000 : ℚ),(3967476972041/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(310529132529/2500000000000 : ℚ),(1242116530117/10000000000000 : ℚ)⟩, ⟨(734527476311/5000000000000 : ℚ),(1469054952623/10000000000000 : ℚ)⟩, ⟨(4078917653097/5000000000000 : ℚ),(1631567061239/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2176322699317/10000000000000 : ℚ),(1088161349659/5000000000000 : ℚ)⟩, ⟨(1145809808913/5000000000000 : ℚ),(2291619617827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-75904004839951/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (210072879144801/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8839015110160399/33295625000000000 : ℚ), (-203588047023031/635000000000000 : ℚ), (-127917744768317/101250000000000 : ℚ)]
          pairSlope := ![(1763706997976243/2080976562500000 : ℚ), (9428549463903/9921875000000 : ℚ), (14203977848179/6328125000000 : ℚ)]
          pairLower := ![(4973/11072 : ℚ), (689/1392 : ℚ), (109/128 : ℚ)]
          pairUpper := ![(193/344 : ℚ), (17/29 : ℚ), (211/224 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446494146117/2000000000000 : ℚ),(1116235365293/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3890238502681/10000000000000 : ℚ),(1945119251341/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(230403688511/2000000000000 : ℚ),(288004610639/2500000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(2100375478703/10000000000000 : ℚ),(131273467419/625000000000 : ℚ)⟩, ⟨(2364490064109/10000000000000 : ℚ),(236449006411/1000000000000 : ℚ)⟩, ⟨(8509283239571/10000000000000 : ℚ),(2127320809893/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-30398649268803/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (83241401948749/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-140702510411306807/532730000000000000 : ℚ), (-1625872076749/5080000000000 : ℚ), (-1047726532990559/810000000000000 : ℚ)]
          pairSlope := ![(3472983017938099/4161953125000000 : ℚ), (74509251434757/79375000000000 : ℚ), (14389156085213/6328125000000 : ℚ)]
          pairLower := ![(4973/11072 : ℚ), (689/1392 : ℚ), (109/128 : ℚ)]
          pairUpper := ![(193/344 : ℚ), (17/29 : ℚ), (211/224 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2171332090627/10000000000000 : ℚ),(542833022657/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3783700088579/10000000000000 : ℚ),(189185004429/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(553412615683/5000000000000 : ℚ),(1106825231367/10000000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(31883567457/156250000000 : ℚ),(2040548317249/10000000000000 : ℚ)⟩, ⟨(2302184043937/10000000000000 : ℚ),(1151092021969/5000000000000 : ℚ)⟩, ⟨(2120970901669/2500000000000 : ℚ),(8483883606677/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-82483922649517/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (221361721417899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-156424262024121419/527485000000000000 : ℚ), (-203588047023031/635000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
          pairSlope := ![(7482074373650497/8241953125000000 : ℚ), (9428549463903/9921875000000 : ℚ), (187968964937/74218750000 : ℚ)]
          pairLower := ![(10421/22144 : ℚ), (689/1392 : ℚ), (237/256 : ℚ)]
          pairUpper := ![(25/43 : ℚ), (17/29 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(303249715623/1250000000000 : ℚ),(485199544997/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(512411392171/1250000000000 : ℚ),(4099291137369/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(653332069861/5000000000000 : ℚ),(1306664139723/10000000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(462490896869/2000000000000 : ℚ),(1156227242173/5000000000000 : ℚ)⟩, ⟨(2364490064109/10000000000000 : ℚ),(236449006411/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-33084723254237/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (87849749147237/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19492636915910513/65935625000000000 : ℚ), (-1625872076749/5080000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
          pairSlope := ![(1845348006635293/2060488281250000 : ℚ), (74509251434757/79375000000000 : ℚ), (477735045889/185546875000 : ℚ)]
          pairLower := ![(10421/22144 : ℚ), (689/1392 : ℚ), (237/256 : ℚ)]
          pairUpper := ![(25/43 : ℚ), (17/29 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1181597259079/5000000000000 : ℚ),(2363194518159/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3993170415783/10000000000000 : ℚ),(499146301973/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1258336049187/10000000000000 : ℚ),(314584012297/2500000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(450118400227/2000000000000 : ℚ),(140662000071/625000000000 : ℚ)⟩, ⟨(2302184043937/10000000000000 : ℚ),(1151092021969/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell010RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0101Data) reserveBounds (by decide +kernel)

private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  covered_rational_split 2 cell0100Proof cell0101Proof

private def cell011Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 0 (61/64 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-10488059569641/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (33287544025299/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6154306966900609/36862500000000000 : ℚ), (-11031567294861567/54590000000000000 : ℚ), (-166746287790379/146000000000000 : ℚ)]
            pairSlope := ![(734019258144271/1151953125000000 : ℚ), (243150311494679/341187500000000 : ℚ), (3611428087463/1710937500000 : ℚ)]
            pairLower := ![(2027/5536 : ℚ), (557/1360 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(343/704 : ℚ), (173/344 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192795212677/1250000000000 : ℚ),(1542361701417/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1541090001171/5000000000000 : ℚ),(3082180002343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(663553129183/10000000000000 : ℚ),(20736035287/312500000000 : ℚ)⟩, ⟨(224488440547/2500000000000 : ℚ),(897953762189/10000000000000 : ℚ)⟩, ⟨(86573732181/156250000000 : ℚ),(1108143771917/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(781603846203/5000000000000 : ℚ),(1563207692407/10000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-4171677007167/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (65500873384573/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-303582316866127/1843125000000000 : ℚ), (-1364937544428021/6823750000000000 : ℚ), (-42602602746887/36500000000000 : ℚ)]
            pairSlope := ![(71673606586637/115195312500000 : ℚ), (476349443259943/682375000000000 : ℚ), (2282521236611/1069335937500 : ℚ)]
            pairLower := ![(2027/5536 : ℚ), (557/1360 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(343/704 : ℚ), (173/344 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297976929083/2000000000000 : ℚ),(186235580677/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2977312426571/10000000000000 : ℚ),(744328106643/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(631042464327/10000000000000 : ℚ),(78880308041/1250000000000 : ℚ)⟩, ⟨(53672250529/625000000000 : ℚ),(171751201693/2000000000000 : ℚ)⟩, ⟨(5480464117459/10000000000000 : ℚ),(274023205873/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(1510396833717/10000000000000 : ℚ),(755198416859/5000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-11866840408789/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (179897473481319/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29145581050228237/147650000000000000 : ℚ), (-11031567294861567/54590000000000000 : ℚ), (-63585273597/42968750000 : ℚ)]
            pairSlope := ![(1630344643781711/2307031250000000 : ℚ), (243150311494679/341187500000000 : ℚ), (106554023597/42968750000 : ℚ)]
            pairLower := ![(4351/11072 : ℚ), (557/1360 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(181/352 : ℚ), (173/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(872561794763/5000000000000 : ℚ),(1745123589527/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1665717347049/5000000000000 : ℚ),(3331434694099/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(803119399847/10000000000000 : ℚ),(100389924981/1250000000000 : ℚ)⟩, ⟨(224488440547/2500000000000 : ℚ),(897953762189/10000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩]
            upperPowers := ![⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(781603846203/5000000000000 : ℚ),(1563207692407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-23654510701707/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (70960020012431/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-28841921134971851/147650000000000000 : ℚ), (-1364937544428021/6823750000000000 : ℚ), (-10446638826849/6875000000000 : ℚ)]
            pairSlope := ![(1596758255676573/2307031250000000 : ℚ), (476349443259943/682375000000000 : ℚ), (17321638826849/6875000000000 : ℚ)]
            pairLower := ![(4351/11072 : ℚ), (557/1360 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(181/352 : ℚ), (173/344 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1689607907263/10000000000000 : ℚ),(26400123551/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322545545511/1000000000000 : ℚ),(3225455455111/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(766475481619/10000000000000 : ℚ),(38323774081/500000000000 : ℚ)⟩, ⟨(53672250529/625000000000 : ℚ),(171751201693/2000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(1510396833717/10000000000000 : ℚ),(755198416859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-51147651493143/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (163842632697177/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47296162510758141/289802500000000000 : ℚ), (-21447608299540387/107700000000000000 : ℚ), (-3099982842235283/2690000000000000 : ℚ)]
            pairSlope := ![(710728483165041/1132041015625000 : ℚ), (4750931504401031/6731250000000000 : ℚ), (22296819943269/10507812500000 : ℚ)]
            pairLower := ![(1013/2784 : ℚ), (281/688 : ℚ), (233/288 : ℚ)]
            pairUpper := ![(5431/11264 : ℚ), (1381/2768 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1504342690973/10000000000000 : ℚ),(752171345487/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121364913109/400000000000 : ℚ),(1517061413863/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(652436995243/10000000000000 : ℚ),(163109248811/2500000000000 : ℚ)⟩, ⟨(222822113459/2500000000000 : ℚ),(891288453837/10000000000000 : ℚ)⟩, ⟨(705360739061/1250000000000 : ℚ),(5642885912489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(87193749191/625000000000 : ℚ),(1395099987057/10000000000000 : ℚ)⟩, ⟨(305988071313/2000000000000 : ℚ),(764970178283/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-20334827708549/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (64449791973567/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18656259197011987/115921000000000000 : ℚ), (-1970632715771/10000000000000 : ℚ), (-396074515321761/336250000000000 : ℚ)]
            pairSlope := ![(69368572781871/113204101562500 : ℚ), (431973527957/625000000000 : ℚ), (5637714359913/2626953125000 : ℚ)]
            pairLower := ![(1013/2784 : ℚ), (281/688 : ℚ), (233/288 : ℚ)]
            pairUpper := ![(5431/11264 : ℚ), (1381/2768 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(726243846733/5000000000000 : ℚ),(1452487693467/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1464767999399/5000000000000 : ℚ),(2929535998799/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(620276874209/10000000000000 : ℚ),(62027687421/1000000000000 : ℚ)⟩, ⟨(852264059947/10000000000000 : ℚ),(213066014987/2500000000000 : ℚ)⟩, ⟨(1116681797963/2000000000000 : ℚ),(697926123727/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1345131344239/10000000000000 : ℚ),(16814141803/125000000000 : ℚ)⟩, ⟨(1477664637457/10000000000000 : ℚ),(738832318729/5000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-57575363823583/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (35304234434559/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9224268842100639/48145000000000000 : ℚ), (-21447608299540387/107700000000000000 : ℚ), (-127684022417/85937500000 : ℚ)]
            pairSlope := ![(130365105968053/188066406250000 : ℚ), (4750931504401031/6731250000000000 : ℚ), (213621522417/85937500000 : ℚ)]
            pairLower := ![(723/1856 : ℚ), (281/688 : ℚ), (521/576 : ℚ)]
            pairUpper := ![(1429/2816 : ℚ), (1381/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1693393053633/10000000000000 : ℚ),(846696526817/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(204306912237/625000000000 : ℚ),(3268910595793/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(784355377889/10000000000000 : ℚ),(78435537789/1000000000000 : ℚ)⟩, ⟨(222822113459/2500000000000 : ℚ),(891288453837/10000000000000 : ℚ)⟩, ⟨(7626427528699/10000000000000 : ℚ),(76264275287/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(1601691465463/10000000000000 : ℚ),(200211433183/1250000000000 : ℚ)⟩, ⟨(305988071313/2000000000000 : ℚ),(764970178283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-22940535224093/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (13917891800021/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18245996169800959/96290000000000000 : ℚ), (-1970632715771/10000000000000 : ℚ), (-6555978056569/4296875000000 : ℚ)]
            pairSlope := ![(15950751254251/23508300781250 : ℚ), (431973527957/625000000000 : ℚ), (10852853056569/4296875000000 : ℚ)]
            pairLower := ![(723/1856 : ℚ), (281/688 : ℚ), (521/576 : ℚ)]
            pairUpper := ![(1429/2816 : ℚ), (1381/2768 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(819304829431/5000000000000 : ℚ),(1638609658863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3163157227277/10000000000000 : ℚ),(1581578613639/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37411997721/500000000000 : ℚ),(748239954421/10000000000000 : ℚ)⟩, ⟨(852264059947/10000000000000 : ℚ),(213066014987/2500000000000 : ℚ)⟩, ⟨(7588254876317/10000000000000 : ℚ),(3794127438159/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(387069408721/2500000000000 : ℚ),(309655526977/2000000000000 : ℚ)⟩, ⟨(1477664637457/10000000000000 : ℚ),(738832318729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (61/64 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-75782002796793/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (209860218609723/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-38418291009439361/140790000000000000 : ℚ), (-1518885712796017/4855000000000000 : ℚ), (-12137277389131/10000000000000 : ℚ)]
            pairSlope := ![(1897937473566871/2199843750000000 : ℚ), (56794020846339/60687500000000 : ℚ), (2053811222323/937500000000 : ℚ)]
            pairLower := ![(5011/11072 : ℚ), (1333/2720 : ℚ), (93/112 : ℚ)]
            pairUpper := ![(25/44 : ℚ), (25/43 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1114441217599/5000000000000 : ℚ),(2228882435199/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242893771539/625000000000 : ℚ),(31090402757/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1175940855383/10000000000000 : ℚ),(146992606923/1250000000000 : ℚ)⟩, ⟨(728912447843/5000000000000 : ℚ),(1457824895687/10000000000000 : ℚ)⟩, ⟨(3026811004293/5000000000000 : ℚ),(6053622008587/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩, ⟨(462490896869/2000000000000 : ℚ),(1156227242173/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-30348884824087/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (83154658045503/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2549480254750383/9386000000000000 : ℚ), (-2083897019049899/6675625000000000 : ℚ), (-49670352539957/40000000000000 : ℚ)]
            pairSlope := ![(155803694715141/183320312500000 : ℚ), (616844948791019/667562500000000 : ℚ), (5544362076911/2500000000000 : ℚ)]
            pairLower := ![(5011/11072 : ℚ), (1333/2720 : ℚ), (93/112 : ℚ)]
            pairUpper := ![(25/44 : ℚ), (25/43 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2167777487433/10000000000000 : ℚ),(1083888743717/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1889878591943/5000000000000 : ℚ),(3779757183887/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56511963859/500000000000 : ℚ),(1130239277181/10000000000000 : ℚ)⟩, ⟨(703377430943/5000000000000 : ℚ),(1406754861887/10000000000000 : ℚ)⟩, ⟨(5997614477607/10000000000000 : ℚ),(749701809701/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩, ⟨(450118400227/2000000000000 : ℚ),(140662000071/625000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-83128618616203/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (8897980601457/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-43150490772695689/140255000000000000 : ℚ), (-1518885712796017/4855000000000000 : ℚ), (-471628949457/312500000000 : ℚ)]
            pairSlope := ![(1018515277206977/1095742187500000 : ℚ), (56794020846339/60687500000000 : ℚ), (784128949457/312500000000 : ℚ)]
            pairLower := ![(10535/22144 : ℚ), (1333/2720 : ℚ), (205/224 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (25/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2444959371063/10000000000000 : ℚ),(305619921383/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4119435463637/10000000000000 : ℚ),(2059717731819/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1345618227451/10000000000000 : ℚ),(336404556863/2500000000000 : ℚ)⟩, ⟨(728912447843/5000000000000 : ℚ),(1457824895687/10000000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(462490896869/2000000000000 : ℚ),(1156227242173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-33348121835711/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (88294180787769/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-86094156872771719/280510000000000000 : ℚ), (-2083897019049899/6675625000000000 : ℚ), (-368184358643/237500000000 : ℚ)]
            pairSlope := ![(2011033578686473/2191484375000000 : ℚ), (616844948791019/667562500000000 : ℚ), (605684358643/237500000000 : ℚ)]
            pairLower := ![(10535/22144 : ℚ), (1333/2720 : ℚ), (205/224 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (25/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2382008702549/10000000000000 : ℚ),(47640174051/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4013371853989/10000000000000 : ℚ),(401337185399/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(259310904703/2000000000000 : ℚ),(324138630879/2500000000000 : ℚ)⟩, ⟨(703377430943/5000000000000 : ℚ),(1406754861887/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(450118400227/2000000000000 : ℚ),(140662000071/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-74387845883699/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (207421001591319/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9316921324099103/34700000000000000 : ℚ), (-2047940237386501/6615937500000000 : ℚ), (-721514893274979/590000000000000 : ℚ)]
            pairSlope := ![(462899554273299/542187500000000 : ℚ), (6148568246594117/6615937500000000 : ℚ), (20286069141447/9218750000000 : ℚ)]
            pairLower := ![(2509/5568 : ℚ), (673/1376 : ℚ), (481/576 : ℚ)]
            pairUpper := ![(397/704 : ℚ), (100/173 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2187877820107/10000000000000 : ℚ),(546969455027/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1920564829549/5000000000000 : ℚ),(3841129659099/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(581077257403/5000000000000 : ℚ),(1162154514807/10000000000000 : ℚ)⟩, ⟨(362502420301/2500000000000 : ℚ),(290001936241/2000000000000 : ℚ)⟩, ⟨(1229365430343/2000000000000 : ℚ),(1536706787929/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(106477585121/500000000000 : ℚ),(2129551702421/10000000000000 : ℚ)⟩, ⟨(2276541237407/10000000000000 : ℚ),(71141913669/312500000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-29780316303819/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (82159890724549/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18542731074008853/69400000000000000 : ℚ), (-21792442070645179/70570000000000000 : ℚ), (-738275631177907/590000000000000 : ℚ)]
            pairSlope := ![(911712151837179/1084375000000000 : ℚ), (1011608811203193/1102656250000000 : ℚ), (4107760135767/1843750000000 : ℚ)]
            pairLower := ![(2509/5568 : ℚ), (673/1376 : ℚ), (481/576 : ℚ)]
            pairUpper := ![(397/704 : ℚ), (100/173 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2127165450271/10000000000000 : ℚ),(66473920321/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3734540487479/10000000000000 : ℚ),(93363512187/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(558372408427/5000000000000 : ℚ),(223348963371/2000000000000 : ℚ)⟩, ⟨(139907415313/1000000000000 : ℚ),(1399074153131/10000000000000 : ℚ)⟩, ⟨(6091680689111/10000000000000 : ℚ),(761460086139/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2069422091501/10000000000000 : ℚ),(1034711045751/5000000000000 : ℚ)⟩, ⟨(553749344413/2500000000000 : ℚ),(2214997377653/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-81267692977183/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (219300966912357/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-107992146033031/358671875000000 : ℚ), (-2047940237386501/6615937500000000 : ℚ), (-11239738631309/7421875000000 : ℚ)]
            pairSlope := ![(41098914078431/44833984375000 : ℚ), (6148568246594117/6615937500000000 : ℚ), (18661613631309/7421875000000 : ℚ)]
            pairLower := ![(1755/3712 : ℚ), (673/1376 : ℚ), (1057/1152 : ℚ)]
            pairUpper := ![(103/176 : ℚ), (100/173 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2390226264033/10000000000000 : ℚ),(1195113132017/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(812225803379/2000000000000 : ℚ),(63455140889/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(1323142787511/10000000000000 : ℚ),(165392848439/1250000000000 : ℚ)⟩, ⟨(362502420301/2500000000000 : ℚ),(290001936241/2000000000000 : ℚ)⟩, ⟨(3963243687149/5000000000000 : ℚ),(7926487374299/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2353836557503/10000000000000 : ℚ),(36778696211/156250000000 : ℚ)⟩, ⟨(2276541237407/10000000000000 : ℚ),(71141913669/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-32587921479537/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (17401595711841/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13784241465033691/45910000000000000 : ℚ), (-21792442070645179/70570000000000000 : ℚ), (-2886516363641/1855468750000 : ℚ)]
            pairSlope := ![(324460847615597/358671875000000 : ℚ), (1011608811203193/1102656250000000 : ℚ), (4741985113641/1855468750000 : ℚ)]
            pairLower := ![(1755/3712 : ℚ), (673/1376 : ℚ), (1057/1152 : ℚ)]
            pairUpper := ![(103/176 : ℚ), (100/173 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581927169277/2500000000000 : ℚ),(2327708677109/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3954908116327/10000000000000 : ℚ),(494363514541/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1274500973263/10000000000000 : ℚ),(79656310829/625000000000 : ℚ)⟩, ⟨(139907415313/1000000000000 : ℚ),(1399074153131/10000000000000 : ℚ)⟩, ⟨(7892451060603/10000000000000 : ℚ),(1973112765151/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1145809808913/5000000000000 : ℚ),(2291619617827/10000000000000 : ℚ)⟩, ⟨(553749344413/2500000000000 : ℚ),(2214997377653/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (13/32 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (13/32 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 0 (63/64 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-39668288340633/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (139613363949339/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-94204642360647/826250000000000 : ℚ), (-63365881219977/317750000000000 : ℚ), (-114804124520023/171250000000000 : ℚ)]
          pairSlope := ![(649744602573/1291015625000 : ℚ), (70183536013877/99296875000000 : ℚ), (16269903456391/10703125000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (189/464 : ℚ), (131/208 : ℚ)]
          pairUpper := ![(2421/5632 : ℚ), (705/1408 : ℚ), (661/832 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(583357181479/5000000000000 : ℚ),(1166714362959/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20198692701/78125000000 : ℚ),(2585432665729/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(176961307891/2000000000000 : ℚ),(13825102179/156250000000 : ℚ)⟩, ⟨(573973034499/2000000000000 : ℚ),(179366573281/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1023285421613/10000000000000 : ℚ),(511642710807/5000000000000 : ℚ)⟩, ⟨(48276243547/312500000000 : ℚ),(308967958701/2000000000000 : ℚ)⟩, ⟨(5372927242709/10000000000000 : ℚ),(537292724271/1000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-15696909184541/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (10932197618881/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14767322552723/132200000000000 : ℚ), (-156767337697969/794375000000000 : ℚ), (-743663877799/1096000000000 : ℚ)]
          pairSlope := ![(1260205387199/2582031250000 : ℚ), (34365401663021/49648437500000 : ℚ), (16296723896011/10703125000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (189/464 : ℚ), (131/208 : ℚ)]
          pairUpper := ![(2421/5632 : ℚ), (705/1408 : ℚ), (661/832 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(560603899447/5000000000000 : ℚ),(224241559779/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2484590367927/10000000000000 : ℚ),(310573795991/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(845951597631/10000000000000 : ℚ),(13217993713/156250000000 : ℚ)⟩, ⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(490493660297/5000000000000 : ℚ),(196197464119/2000000000000 : ℚ)⟩, ⟨(298464557757/2000000000000 : ℚ),(746161394393/5000000000000 : ℚ)⟩, ⟨(5311471631831/10000000000000 : ℚ),(663933953979/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-8940636156387/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (150522560935371/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12942086574898443/95770000000000000 : ℚ), (-63365881219977/317750000000000 : ℚ), (-1053492188730601/1170000000000000 : ℚ)]
          pairSlope := ![(8360496581327/14964062500000 : ℚ), (70183536013877/99296875000000 : ℚ), (2561881979959/1406250000000 : ℚ)]
          pairLower := ![(39/116 : ℚ), (189/464 : ℚ), (601/832 : ℚ)]
          pairUpper := ![(1277/2816 : ℚ), (705/1408 : ℚ), (359/416 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1314799434761/10000000000000 : ℚ),(657399717381/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348431854017/1250000000000 : ℚ),(2787454832137/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26351653567/500000000000 : ℚ),(527033071341/10000000000000 : ℚ)⟩, ⟨(176961307891/2000000000000 : ℚ),(13825102179/156250000000 : ℚ)⟩, ⟨(4155545993373/10000000000000 : ℚ),(2077772996687/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(236448880433/2000000000000 : ℚ),(591122201083/5000000000000 : ℚ)⟩, ⟨(48276243547/312500000000 : ℚ),(308967958701/2000000000000 : ℚ)⟩, ⟨(1679356993333/2500000000000 : ℚ),(6717427973333/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-17728423916179/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (59062673705409/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-508757461267689/3830800000000000 : ℚ), (-156767337697969/794375000000000 : ℚ), (-214396581718777/234000000000000 : ℚ)]
          pairSlope := ![(203309101409381/374101562500000 : ℚ), (34365401663021/49648437500000 : ℚ), (2579599375163/1406250000000 : ℚ)]
          pairLower := ![(39/116 : ℚ), (189/464 : ℚ), (601/832 : ℚ)]
          pairUpper := ![(1277/2816 : ℚ), (705/1408 : ℚ), (359/416 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1266315994011/10000000000000 : ℚ),(316578998503/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2684666986609/10000000000000 : ℚ),(268466698661/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(249538869523/5000000000000 : ℚ),(499077739047/10000000000000 : ℚ)⟩, ⟨(845951597631/10000000000000 : ℚ),(13217993713/156250000000 : ℚ)⟩, ⟨(4088515520333/10000000000000 : ℚ),(2044257760167/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(227282069069/2000000000000 : ℚ),(568205172673/5000000000000 : ℚ)⟩, ⟨(298464557757/2000000000000 : ℚ),(746161394393/5000000000000 : ℚ)⟩, ⟨(833514361937/1250000000000 : ℚ),(6668114895497/10000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-41158523905357/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (142893129272913/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-760126742147/6250000000000 : ℚ), (-1852834227851/9500000000000 : ℚ), (-329044140393379/430000000000000 : ℚ)]
        pairSlope := ![(257626765253/488281250000 : ℚ), (6718524721953/9648437500000 : ℚ), (893538132103/537500000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (13/32 : ℚ), (257/400 : ℚ)]
        pairUpper := ![(2535/5632 : ℚ), (1391/2816 : ℚ), (343/400 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151318102593/1250000000000 : ℚ),(242108964149/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2646169060609/10000000000000 : ℚ),(264616906061/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(9464713627/31250000000 : ℚ),(3028708360641/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(144830946987/1250000000000 : ℚ),(1158647575897/10000000000000 : ℚ)⟩, ⟨(744637835219/5000000000000 : ℚ),(1489275670439/10000000000000 : ℚ)⟩, ⟨(1650715222263/2500000000000 : ℚ),(6602860889053/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-16297728321221/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (55983291953721/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-92472761205397/775000000000000 : ℚ), (-9163828690277/47500000000000 : ℚ), (-166955216340961/215000000000000 : ℚ)]
        pairSlope := ![(7756604980267/15136718750000 : ℚ), (3288233239467/4824218750000 : ℚ), (1794925320219/1075000000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (13/32 : ℚ), (257/400 : ℚ)]
        pairUpper := ![(2535/5632 : ℚ), (1391/2816 : ℚ), (343/400 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(582061725757/5000000000000 : ℚ),(232824690303/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(508939017761/2000000000000 : ℚ),(1272347544403/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1481225286213/5000000000000 : ℚ),(2962450572427/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(556656298673/5000000000000 : ℚ),(1113312597347/10000000000000 : ℚ)⟩, ⟨(1437672013749/10000000000000 : ℚ),(1150137611/8000000000 : ℚ)⟩, ⟨(102379706451/156250000000 : ℚ),(1310460242573/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (63/64 : ℚ)
    (.split 1 (1/2 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-62292836104029/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (185494495158369/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-326575845077537/1565000000000000 : ℚ), (-170214493101561/545000000000000 : ℚ), (-105479180807337/128750000000000 : ℚ)]
            pairSlope := ![(35697015689007/48906250000000 : ℚ), (63662712847657/68125000000000 : ℚ), (3449389739887/2011718750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (55/112 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(361/696 : ℚ), (51/88 : ℚ), (43/52 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114508889897/625000000000 : ℚ),(1832142238353/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3435083243673/10000000000000 : ℚ),(1717541621837/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1699121746037/10000000000000 : ℚ),(849560873019/5000000000000 : ℚ)⟩, ⟨(2292642086927/10000000000000 : ℚ),(143290130433/625000000000 : ℚ)⟩, ⟨(5986263124999/10000000000000 : ℚ),(9578021/16000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-24856405132017/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (73233711161787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-64696567168733/313000000000000 : ℚ), (-339669854204053/1090000000000000 : ℚ), (-857117370016521/1030000000000000 : ℚ)]
            pairSlope := ![(34993332601383/48906250000000 : ℚ), (62855709476483/68125000000000 : ℚ), (13867970295153/8046875000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (55/112 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(361/696 : ℚ), (51/88 : ℚ), (43/52 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(443864377357/2500000000000 : ℚ),(1775457509429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(416100631601/1250000000000 : ℚ),(3328805052809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1644255852373/10000000000000 : ℚ),(822127926187/5000000000000 : ℚ)⟩, ⟨(557738525929/2500000000000 : ℚ),(2230954103717/10000000000000 : ℚ)⟩, ⟨(370603123409/625000000000 : ℚ),(1185929994909/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-67772983948499/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (195608228712903/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-467569507913/2000000000000 : ℚ), (-170214493101561/545000000000000 : ℚ), (-1221837228144513/1190000000000000 : ℚ)]
            pairSlope := ![(10765671633831/13750000000000 : ℚ), (63662712847657/68125000000000 : ℚ), (4584617198083/2324218750000 : ℚ)]
            pairLower := ![(99/232 : ℚ), (55/112 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(187/348 : ℚ), (51/88 : ℚ), (23/26 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1993323057307/10000000000000 : ℚ),(498330764327/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1811187302897/5000000000000 : ℚ),(724474921159/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(200644593497/2000000000000 : ℚ),(501611483743/5000000000000 : ℚ)⟩, ⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(467356608069/2500000000000 : ℚ),(1869426432277/10000000000000 : ℚ)⟩, ⟨(2292642086927/10000000000000 : ℚ),(143290130433/625000000000 : ℚ)⟩, ⟨(897732877863/1250000000000 : ℚ),(1436372604581/2000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-5417076119313/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (15469463553291/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16243478440493/70000000000000 : ℚ), (-339669854204053/1090000000000000 : ℚ), (-9163257307789/8750000000000 : ℚ)]
            pairSlope := ![(37012521852333/48125000000000 : ℚ), (62855709476483/68125000000000 : ℚ), (544339067649/273437500000 : ℚ)]
            pairLower := ![(99/232 : ℚ), (55/112 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(187/348 : ℚ), (51/88 : ℚ), (23/26 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193467004261/1000000000000 : ℚ),(1934670042611/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1757893585601/5000000000000 : ℚ),(3515787171203/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(480700784649/5000000000000 : ℚ),(961401569299/10000000000000 : ℚ)⟩, ⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(226533017577/1250000000000 : ℚ),(1812264140617/10000000000000 : ℚ)⟩, ⟨(557738525929/2500000000000 : ℚ),(2230954103717/10000000000000 : ℚ)⟩, ⟨(7137972034599/10000000000000 : ℚ),(35689860173/50000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-61167583047269/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (183377642053527/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-83739960280957/400000000000000 : ℚ), (-147641351008843/482000000000000 : ℚ), (-21050212890089/27500000000000 : ℚ)]
            pairSlope := ![(9144614469969/12500000000000 : ℚ), (69511980310323/75312500000000 : ℚ), (2826817491277/1718750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (453/928 : ℚ), (283/416 : ℚ)]
            pairUpper := ![(183/352 : ℚ), (50/87 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(449761640053/2500000000000 : ℚ),(1799046560213/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13583529041/40000000000 : ℚ),(3395882260251/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(288479930871/2000000000000 : ℚ),(360599913589/2500000000000 : ℚ)⟩, ⟨(3534039369077/10000000000000 : ℚ),(1767019684539/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(854914641947/5000000000000 : ℚ),(341965856779/2000000000000 : ℚ)⟩, ⟨(280173491723/1250000000000 : ℚ),(448277586757/2000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-24399162972783/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (72373536381729/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5184522414169/25000000000000 : ℚ), (-736292286874329/2410000000000000 : ℚ), (-427107138160613/550000000000000 : ℚ)]
            pairSlope := ![(560311613543/781250000000 : ℚ), (17151401559333/18828125000000 : ℚ), (14189090027879/8593750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (453/928 : ℚ), (283/416 : ℚ)]
            pairUpper := ![(183/352 : ℚ), (50/87 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1742797355197/10000000000000 : ℚ),(871398677599/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3289706199169/10000000000000 : ℚ),(328970619917/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(695797918597/5000000000000 : ℚ),(278319167439/2000000000000 : ℚ)⟩, ⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1654810135363/10000000000000 : ℚ),(413702533841/2500000000000 : ℚ)⟩, ⟨(218016602383/1000000000000 : ℚ),(2180166023831/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-13384782524689/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (194061649923279/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2610009229118819/11070000000000000 : ℚ), (-147641351008843/482000000000000 : ℚ), (-1875574173041497/1910000000000000 : ℚ)]
            pairSlope := ![(17023537232779/21621093750000 : ℚ), (69511980310323/75312500000000 : ℚ), (14318855113771/7460937500000 : ℚ)]
            pairLower := ![(383/896 : ℚ), (453/928 : ℚ), (1265/1664 : ℚ)]
            pairUpper := ![(95/176 : ℚ), (50/87 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492087592819/2500000000000 : ℚ),(1968350371277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1796867128919/5000000000000 : ℚ),(3593734257839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(503935632777/5000000000000 : ℚ),(201574253111/2000000000000 : ℚ)⟩, ⟨(288479930871/2000000000000 : ℚ),(360599913589/2500000000000 : ℚ)⟩, ⟨(2385066288421/5000000000000 : ℚ),(4770132576843/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(946105431031/5000000000000 : ℚ),(1892210862063/10000000000000 : ℚ)⟩, ⟨(280173491723/1250000000000 : ℚ),(448277586757/2000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-26739806764171/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (76717856971943/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-863688024873257/3690000000000000 : ℚ), (-736292286874329/2410000000000000 : ℚ), (-955715592220037/955000000000000 : ℚ)]
            pairSlope := ![(696869781377/900878906250 : ℚ), (17151401559333/18828125000000 : ℚ), (28878732058059/14921875000000 : ℚ)]
            pairLower := ![(383/896 : ℚ), (453/928 : ℚ), (1265/1664 : ℚ)]
            pairUpper := ![(95/176 : ℚ), (50/87 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1909986197439/10000000000000 : ℚ),(5968706867/31250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1743587658453/5000000000000 : ℚ),(3487175316907/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(96593877911/1000000000000 : ℚ),(965938779111/10000000000000 : ℚ)⟩, ⟨(695797918597/5000000000000 : ℚ),(278319167439/2000000000000 : ℚ)⟩, ⟨(470519156493/1000000000000 : ℚ),(4705191564931/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(917381720803/5000000000000 : ℚ),(1834763441607/10000000000000 : ℚ)⟩, ⟨(218016602383/1000000000000 : ℚ),(2180166023831/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-60768832657611/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (182624049012807/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5148729200187/24687500000000 : ℚ), (-185998744212293/610000000000000 : ℚ), (-203882107920479/257500000000000 : ℚ)]
          pairSlope := ![(4503094026299/6171875000000 : ℚ), (8772193626867/9531250000000 : ℚ), (2162004318657/1287500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (343/704 : ℚ), (553/800 : ℚ)]
          pairUpper := ![(365/704 : ℚ), (101/176 : ℚ), (41/50 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71492744303/400000000000 : ℚ),(223414825947/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338192683357/1000000000000 : ℚ),(3381926833571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(1844951245317/5000000000000 : ℚ),(737980498127/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1697245064133/10000000000000 : ℚ),(848622532067/5000000000000 : ℚ)⟩, ⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(5851906809291/10000000000000 : ℚ),(1462976702323/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-24237169548281/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (72067387177797/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8159849553027/39500000000000 : ℚ), (-11593803431149/38125000000000 : ℚ), (-827857127520651/1030000000000000 : ℚ)]
          pairSlope := ![(2207135515541/3085937500000 : ℚ), (2164273198461/2382812500000 : ℚ), (2171726103359/1287500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (343/704 : ℚ), (553/800 : ℚ)]
          pairUpper := ![(365/704 : ℚ), (101/176 : ℚ), (41/50 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108201649769/625000000000 : ℚ),(346245279261/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3275790326263/10000000000000 : ℚ),(409473790783/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(3622402015891/10000000000000 : ℚ),(905600503973/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1642406157679/10000000000000 : ℚ),(20530076971/125000000000 : ℚ)⟩, ⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(23176512477/40000000000 : ℚ),(5794128119251/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-66109540036947/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (192571432192449/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-181438578978981/777500000000000 : ℚ), (-185998744212293/610000000000000 : ℚ), (-3584003525007781/3570000000000000 : ℚ)]
          pairSlope := ![(380025754449/485937500000 : ℚ), (8772193626867/9531250000000 : ℚ), (542611035401/278906250000 : ℚ)]
          pairLower := ![(1201/2816 : ℚ), (343/704 : ℚ), (2459/3200 : ℚ)]
          pairUpper := ![(189/352 : ℚ), (101/176 : ℚ), (22/25 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1944398236379/10000000000000 : ℚ),(97219911819/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3566137633193/10000000000000 : ℚ),(1783068816597/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6260917499/62500000000 : ℚ),(1001746799841/10000000000000 : ℚ)⟩, ⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(2455348206157/5000000000000 : ℚ),(982139282463/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(373088339263/2000000000000 : ℚ),(466360424079/2500000000000 : ℚ)⟩, ⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(3540570276959/5000000000000 : ℚ),(7081140553919/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-26408431654259/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (76111474794751/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-720343406854241/3110000000000000 : ℚ), (-11593803431149/38125000000000 : ℚ), (-1826994132178529/1785000000000000 : ℚ)]
          pairSlope := ![(74656474541/97187500000 : ℚ), (2164273198461/2382812500000 : ℚ), (1094788537279/557812500000 : ℚ)]
          pairLower := ![(1201/2816 : ℚ), (343/704 : ℚ), (2459/3200 : ℚ)]
          pairUpper := ![(189/352 : ℚ), (101/176 : ℚ), (22/25 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1886316546731/10000000000000 : ℚ),(471579136683/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(345961249067/1000000000000 : ℚ),(3459612490671/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(959960761493/10000000000000 : ℚ),(479980380747/5000000000000 : ℚ)⟩, ⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(4846447512551/10000000000000 : ℚ),(605805939069/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(56510305949/312500000000 : ℚ),(1808329790369/10000000000000 : ℚ)⟩, ⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(7036024587109/10000000000000 : ℚ),(703602458711/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (13/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (13/32 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (63/64 : ℚ)
    (.split 1 (1/2 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-50370744982007/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (162271244213541/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-163988410492153/1047500000000000 : ℚ), (-71530927303833/354800000000000 : ℚ), (-515478545303159/430000000000000 : ℚ)]
            pairSlope := ![(5000023308853/8183593750000 : ℚ), (6160284906699/8662109375000 : ℚ), (14601873397137/6718750000000 : ℚ)]
            pairLower := ![(167/464 : ℚ), (23/56 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(1755/3712 : ℚ), (705/1408 : ℚ), (775/832 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1481492499469/10000000000000 : ℚ),(148149249947/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3005023040991/10000000000000 : ℚ),(93906970031/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(633484400083/10000000000000 : ℚ),(158371100021/2500000000000 : ℚ)⟩, ⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1323142787511/10000000000000 : ℚ),(165392848439/1250000000000 : ℚ)⟩, ⟨(48276243547/312500000000 : ℚ),(308967958701/2000000000000 : ℚ)⟩, ⟨(8256226822611/10000000000000 : ℚ),(2064056705653/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-20020276687093/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (63813574128359/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-40396655650859/261875000000000 : ℚ), (-1770000729413743/8870000000000000 : ℚ), (-1054519778794757/860000000000000 : ℚ)]
            pairSlope := ![(609517620159/1022949218750 : ℚ), (9654071340067/13859375000000 : ℚ), (29556803529487/13437500000000 : ℚ)]
            pairLower := ![(167/464 : ℚ), (23/56 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(1755/3712 : ℚ), (705/1408 : ℚ), (775/832 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(715009881681/5000000000000 : ℚ),(1430019763363/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1450308502917/5000000000000 : ℚ),(580123401167/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(601929806191/10000000000000 : ℚ),(37620612887/625000000000 : ℚ)⟩, ⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1274500973263/10000000000000 : ℚ),(79656310829/625000000000 : ℚ)⟩, ⟨(298464557757/2000000000000 : ℚ),(746161394393/5000000000000 : ℚ)⟩, ⟨(8226981762987/10000000000000 : ℚ),(2056745440747/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-11205340350307/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (173516571870867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-140578167767889/775000000000000 : ℚ), (-71530927303833/354800000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(16202593748511/24218750000000 : ℚ), (6160284906699/8662109375000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(89/232 : ℚ), (23/56 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(689/1392 : ℚ), (705/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1647844169161/10000000000000 : ℚ),(823922084581/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(160663492473/500000000000 : ℚ),(3213269849461/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(150510034189/2000000000000 : ℚ),(376275085473/5000000000000 : ℚ)⟩, ⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(48276243547/312500000000 : ℚ),(308967958701/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-22312211721027/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (68370432448791/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-34722512560869/193750000000000 : ℚ), (-1770000729413743/8870000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(63371388392571/96875000000000 : ℚ), (9654071340067/13859375000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(89/232 : ℚ), (23/56 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(689/1392 : ℚ), (705/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1593729408643/10000000000000 : ℚ),(398432352161/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(310774692949/1000000000000 : ℚ),(3107746929491/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(717349103393/10000000000000 : ℚ),(358674551697/5000000000000 : ℚ)⟩, ⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(298464557757/2000000000000 : ℚ),(746161394393/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-49875252757289/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (161264360827737/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-125220652106883/785000000000000 : ℚ), (-119724549480501/610000000000000 : ℚ), (-178895834965717/153750000000000 : ℚ)]
            pairSlope := ![(948367217413/1533203125000 : ℚ), (26652035466837/38125000000000 : ℚ), (15379524385147/7207031250000 : ℚ)]
            pairLower := ![(81/224 : ℚ), (189/464 : ℚ), (339/416 : ℚ)]
            pairUpper := ![(2687/5632 : ℚ), (689/1392 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(733459599371/5000000000000 : ℚ),(1466919198743/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(597275410473/2000000000000 : ℚ),(1493188526183/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(128312774893/2000000000000 : ℚ),(320781937233/5000000000000 : ℚ)⟩, ⟨(176961307891/2000000000000 : ℚ),(13825102179/156250000000 : ℚ)⟩, ⟨(5754229675991/10000000000000 : ℚ),(719278709499/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1355918401867/10000000000000 : ℚ),(338979600467/2500000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-19819710467631/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (507248048901/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11454416957009/72848000000000 : ℚ), (-236882925552361/1220000000000000 : ℚ), (-1463088070703231/1230000000000000 : ℚ)]
            pairSlope := ![(53662356376937/88925781250000 : ℚ), (10436594278773/15250000000000 : ℚ), (31114461115517/14414062500000 : ℚ)]
            pairLower := ![(81/224 : ℚ), (189/464 : ℚ), (339/416 : ℚ)]
            pairUpper := ![(2687/5632 : ℚ), (689/1392 : ℚ), (237/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1415693604829/10000000000000 : ℚ),(141569360483/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2882091186937/10000000000000 : ℚ),(1441045593469/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(304874959643/5000000000000 : ℚ),(609749919287/10000000000000 : ℚ)⟩, ⟨(845951597631/10000000000000 : ℚ),(13217993713/156250000000 : ℚ)⟩, ⟨(2847819865317/5000000000000 : ℚ),(1139127946127/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1306663638467/10000000000000 : ℚ),(326665909617/2500000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-55849718317251/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (173171254818123/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10495289620287/56450000000000 : ℚ), (-119724549480501/610000000000000 : ℚ), (-8976644541327/6015625000000 : ℚ)]
            pairSlope := ![(59964542638539/88203125000000 : ℚ), (26652035466837/38125000000000 : ℚ), (14992269541327/6015625000000 : ℚ)]
            pairLower := ![(173/448 : ℚ), (189/464 : ℚ), (755/832 : ℚ)]
            pairUpper := ![(705/1408 : ℚ), (689/1392 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328527754807/2000000000000 : ℚ),(410659693509/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400859386153/1250000000000 : ℚ),(128275003569/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(766079499497/10000000000000 : ℚ),(383039749749/5000000000000 : ℚ)⟩, ⟨(176961307891/2000000000000 : ℚ),(13825102179/156250000000 : ℚ)⟩, ⟨(7693496993641/10000000000000 : ℚ),(3846748496821/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48276243547/312500000000 : ℚ),(308967958701/2000000000000 : ℚ)⟩, ⟨(1497497009957/10000000000000 : ℚ),(748748504979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-22240426275939/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (68230369971863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-259353654275407/1411250000000000 : ℚ), (-236882925552361/1220000000000000 : ℚ), (-1316982887899/859375000000 : ℚ)]
            pairSlope := ![(5866138764563/8820312500000 : ℚ), (10436594278773/15250000000000 : ℚ), (2176357887899/859375000000 : ℚ)]
            pairLower := ![(173/448 : ℚ), (189/464 : ℚ), (755/832 : ℚ)]
            pairUpper := ![(705/1408 : ℚ), (689/1392 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1588601876851/10000000000000 : ℚ),(397150469213/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550690226633/5000000000000 : ℚ),(3101380453267/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩, ⟨(845951597631/10000000000000 : ℚ),(13217993713/156250000000 : ℚ)⟩, ⟨(7656229966877/10000000000000 : ℚ),(3828114983439/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(298464557757/2000000000000 : ℚ),(746161394393/5000000000000 : ℚ)⟩, ⟨(722877933263/5000000000000 : ℚ),(1445755866527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (127/128 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-49056273183099/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (159591961022373/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-172861921819319983/1107735000000000000 : ℚ), (-41967437947557573/214805000000000000 : ℚ), (-1015476377263321/860000000000000 : ℚ)]
            pairSlope := ![(26381713742153/43270898437500 : ℚ), (46788558668621/67126562500000 : ℚ), (2314786010139/1075000000000 : ℚ)]
            pairLower := ![(1007/2800 : ℚ), (1139/2800 : ℚ), (657/800 : ℚ)]
            pairUpper := ![(5317/11264 : ℚ), (1391/2816 : ℚ), (743/800 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1442831564207/10000000000000 : ℚ),(90176972763/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2955406685599/10000000000000 : ℚ),(3694258357/12500000000 : ℚ)⟩]
            lowerPowers := ![⟨(632197662693/10000000000000 : ℚ),(316098831347/5000000000000 : ℚ)⟩, ⟨(176326410273/2000000000000 : ℚ),(440816025683/5000000000000 : ℚ)⟩, ⟨(2938011810453/5000000000000 : ℚ),(5876023620907/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1317436980671/10000000000000 : ℚ),(20584952823/156250000000 : ℚ)⟩, ⟨(744637835219/5000000000000 : ℚ),(1489275670439/10000000000000 : ℚ)⟩, ⟨(1638161926209/2000000000000 : ℚ),(4095404815523/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-19488283531161/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (62729214804663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-340639176920909653/2215470000000000000 : ℚ), (-20757046819901/107402500000000 : ℚ), (-1038401977219477/860000000000000 : ℚ)]
            pairSlope := ![(25726424792299/43270898437500 : ℚ), (4580049349491/6712656250000 : ℚ), (2342144097353/1075000000000 : ℚ)]
            pairLower := ![(1007/2800 : ℚ), (1139/2800 : ℚ), (657/800 : ℚ)]
            pairUpper := ![(5317/11264 : ℚ), (1391/2816 : ℚ), (743/800 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21750316441/156250000000 : ℚ),(55680810089/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1425663972833/5000000000000 : ℚ),(2851327945667/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9385696009/156250000000 : ℚ),(600684544577/10000000000000 : ℚ)⟩, ⟨(842860409919/10000000000000 : ℚ),(2633938781/31250000000 : ℚ)⟩, ⟨(5818449938853/10000000000000 : ℚ),(2909224969427/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(25378067407/200000000000 : ℚ),(1268903370351/10000000000000 : ℚ)⟩, ⟨(1437672013749/10000000000000 : ℚ),(1150137611/8000000000 : ℚ)⟩, ⟨(4080297018103/5000000000000 : ℚ),(8160594036207/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-54620685905851/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (170761973562693/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-49290360728493511/272885000000000000 : ℚ), (-41967437947557573/214805000000000000 : ℚ), (-133990218261/89375000000 : ℚ)]
            pairSlope := ![(56893461306913/85276562500000 : ℚ), (46788558668621/67126562500000 : ℚ), (223365218261/89375000000 : ℚ)]
            pairLower := ![(1073/2800 : ℚ), (1139/2800 : ℚ), (1457/1600 : ℚ)]
            pairUpper := ![(1391/2816 : ℚ), (1391/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(321298152387/2000000000000 : ℚ),(100405672621/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3162258769679/10000000000000 : ℚ),(39528234621/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(750399549569/10000000000000 : ℚ),(75039954957/1000000000000 : ℚ)⟩, ⟨(176326410273/2000000000000 : ℚ),(440816025683/5000000000000 : ℚ)⟩, ⟨(7766347817389/10000000000000 : ℚ),(776634781739/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(744637835219/5000000000000 : ℚ),(1489275670439/10000000000000 : ℚ)⟩, ⟨(744637835219/5000000000000 : ℚ),(1489275670439/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-21742040957179/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (67253381850523/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1947780679295773/10915400000000000 : ℚ), (-20757046819901/107402500000000 : ℚ), (-11009384701/7150000000 : ℚ)]
            pairSlope := ![(1738301090988/2664892578125 : ℚ), (4580049349491/6712656250000 : ℚ), (18159384701/7150000000 : ℚ)]
            pairLower := ![(1073/2800 : ℚ), (1139/2800 : ℚ), (1457/1600 : ℚ)]
            pairUpper := ![(1391/2816 : ℚ), (1391/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1553002925511/10000000000000 : ℚ),(194125365689/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382121487787/1250000000000 : ℚ),(3056971902297/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(715261170741/10000000000000 : ℚ),(357630585371/5000000000000 : ℚ)⟩, ⟨(842860409919/10000000000000 : ℚ),(2633938781/31250000000 : ℚ)⟩, ⟨(3865038456187/5000000000000 : ℚ),(61840615299/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(1437672013749/10000000000000 : ℚ),(1150137611/8000000000 : ℚ)⟩, ⟨(1437672013749/10000000000000 : ℚ),(1150137611/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-9670676663569/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (158148359585397/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-95974822384967/620250000000000 : ℚ), (-229423993730533/1187500000000000 : ℚ), (-1907353505783599/1610000000000000 : ℚ)]
            pairSlope := ![(7342830427691/12114257812500 : ℚ), (3209095686027/4638671875000 : ℚ), (15504502997851/7187500000000 : ℚ)]
            pairLower := ![(23/64 : ℚ), (13/32 : ℚ), (1293/1568 : ℚ)]
            pairUpper := ![(10577/22528 : ℚ), (2763/5632 : ℚ), (727/784 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355539583219/2500000000000 : ℚ),(1422158332877/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(585734665131/2000000000000 : ℚ),(366084165707/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(5941302427449/10000000000000 : ℚ),(118826048549/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(162307150637/1250000000000 : ℚ),(1298457205097/10000000000000 : ℚ)⟩, ⟨(1461972638629/10000000000000 : ℚ),(146197263863/1000000000000 : ℚ)⟩, ⟨(4078115713571/5000000000000 : ℚ),(8156231427143/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-3840783547277/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (62145181883741/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3781885623499927/24810000000000000 : ℚ), (-226895892967537/1187500000000000 : ℚ), (-278645483963043/230000000000000 : ℚ)]
            pairSlope := ![(7159148904457/12114257812500 : ℚ), (785152643407/1159667968750 : ℚ), (3922124289013/1796875000000 : ℚ)]
            pairLower := ![(23/64 : ℚ), (13/32 : ℚ), (1293/1568 : ℚ)]
            pairUpper := ![(10577/22528 : ℚ), (2763/5632 : ℚ), (727/784 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68585420487/500000000000 : ℚ),(1371708409741/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(564956198943/2000000000000 : ℚ),(706195248679/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2942146454563/5000000000000 : ℚ),(5884292909127/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1250286765011/10000000000000 : ℚ),(312571691253/2500000000000 : ℚ)⟩, ⟨(1410831529051/10000000000000 : ℚ),(352707882263/2500000000000 : ℚ)⟩, ⟨(4062753394281/5000000000000 : ℚ),(8125506788563/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-53753323265863/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (169049576546577/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-271130793515719/1517500000000000 : ℚ), (-229423993730533/1187500000000000 : ℚ), (-32288738249667/21484375000000 : ℚ)]
            pairSlope := ![(3925325049371/5927734375000 : ℚ), (3209095686027/4638671875000 : ℚ), (53773113249667/21484375000000 : ℚ)]
            pairLower := ![(49/128 : ℚ), (13/32 : ℚ), (2861/3136 : ℚ)]
            pairUpper := ![(2763/5632 : ℚ), (2763/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1580980096053/10000000000000 : ℚ),(790490048027/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125221908553/400000000000 : ℚ),(1565273856913/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(748277175107/10000000000000 : ℚ),(187069293777/2500000000000 : ℚ)⟩, ⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7805179051033/10000000000000 : ℚ),(3902589525517/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1461972638629/10000000000000 : ℚ),(146197263863/1000000000000 : ℚ)⟩, ⟨(1461972638629/10000000000000 : ℚ),(146197263863/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-21390441168023/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (66559233504863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-535589524195577/3035000000000000 : ℚ), (-226895892967537/1187500000000000 : ℚ), (-13265695351527/8593750000000 : ℚ)]
            pairSlope := ![(3836969173323/5927734375000 : ℚ), (785152643407/1159667968750 : ℚ), (21859445351527/8593750000000 : ℚ)]
            pairLower := ![(49/128 : ℚ), (13/32 : ℚ), (2861/3136 : ℚ)]
            pairUpper := ![(2763/5632 : ℚ), (2763/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1527888654857/10000000000000 : ℚ),(763944327429/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1512709852383/5000000000000 : ℚ),(3025419704767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(142640154053/2000000000000 : ℚ),(356600385133/5000000000000 : ℚ)⟩, ⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1942361087971/2500000000000 : ℚ),(1553888870377/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1410831529051/10000000000000 : ℚ),(352707882263/2500000000000 : ℚ)⟩, ⟨(1410831529051/10000000000000 : ℚ),(352707882263/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (63/64 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (63/64 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (29/64 : ℚ)
        (.cell
          { offset := ![(-34752916799221/200000000000000 : ℚ), (-177548869388799/200000000000000 : ℚ), (-17/10 : ℚ), (-13446487376001/40000000000000 : ℚ)]
            slope := ![(128455701024501/200000000000000 : ℚ), (358704504264573/200000000000000 : ℚ), (27/10 : ℚ), (194624461113417/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1168599117658897/4990000000000000 : ℚ), (-2742212041399691/9670000000000000 : ℚ), (-178084734709351/142000000000000 : ℚ)]
            pairSlope := ![(15170260194761/19492187500000 : ℚ), (16544231457369/18886718750000 : ℚ), (619501773111/277343750000 : ℚ)]
            pairLower := ![(415/928 : ℚ), (55/112 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(3819/7424 : ℚ), (1521/2816 : ℚ), (1559/1664 : ℚ)]
            anchorPowers := ![⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(5222025570257/10000000000000 : ℚ),(2611012785129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494356153529/2500000000000 : ℚ),(1977424614117/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(6642676004899/10000000000000 : ℚ),(66426760049/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720831337457/2000000000000 : ℚ),(1802078343643/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(284636331879/2500000000000 : ℚ),(1138545327517/10000000000000 : ℚ)⟩, ⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(66466309921/400000000000 : ℚ),(830828874013/5000000000000 : ℚ)⟩, ⟨(94778695299/500000000000 : ℚ),(1895573905981/10000000000000 : ℚ)⟩, ⟨(4193151424427/5000000000000 : ℚ),(1677260569771/2000000000000 : ℚ)⟩] }
          { offset := ![(-13718227955877/80000000000000 : ℚ), (-72234026793849/80000000000000 : ℚ), (-7/4 : ℚ), (-26865367454587/80000000000000 : ℚ)]
            slope := ![(50169519381421/80000000000000 : ℚ), (144391140693107/80000000000000 : ℚ), (11/4 : ℚ), (76946905285811/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1159741289629031/4990000000000000 : ℚ), (-1365461574338867/4835000000000000 : ℚ), (-1823022427266337/1420000000000000 : ℚ)]
            pairSlope := ![(7448583777253/9746093750000 : ℚ), (1018899221956/1180419921875 : ℚ), (25099445782177/11093750000000 : ℚ)]
            pairLower := ![(415/928 : ℚ), (55/112 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(3819/7424 : ℚ), (1521/2816 : ℚ), (1559/1664 : ℚ)]
            anchorPowers := ![⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(322473333901/625000000000 : ℚ),(5159573342417/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1918954818183/10000000000000 : ℚ),(239869352273/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1640808416967/2500000000000 : ℚ),(6563233667869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34975866039/100000000000 : ℚ),(3497586603901/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21872847601/200000000000 : ℚ),(1093642380051/10000000000000 : ℚ)⟩, ⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(401834453241/2500000000000 : ℚ),(321467562593/2000000000000 : ℚ)⟩, ⟨(1838084826133/10000000000000 : ℚ),(919042413067/5000000000000 : ℚ)⟩, ⟨(4179508239423/5000000000000 : ℚ),(8359016478847/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-45962384710953/200000000000000 : ℚ), (-188472759464417/200000000000000 : ℚ), (-17/10 : ℚ), (-80222963015099/200000000000000 : ℚ)]
            slope := ![(153178400733831/200000000000000 : ℚ), (372446204965389/200000000000000 : ℚ), (27/10 : ℚ), (217521661118751/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-44599791760679/151250000000000 : ℚ), (-216725249397/625000000000 : ℚ), (-3385577899040123/2630000000000000 : ℚ)]
            pairSlope := ![(2124630108713/2363281250000 : ℚ), (132005639271/132812500000 : ℚ), (23320917769279/10273437500000 : ℚ)]
            pairLower := ![(911/1856 : ℚ), (17/32 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(129/232 : ℚ), (51/88 : ℚ), (49/52 : ℚ)]
            anchorPowers := ![⟨(675917422219/5000000000000 : ℚ),(1351834844439/10000000000000 : ℚ)⟩, ⟨(2771658227417/5000000000000 : ℚ),(1108663290967/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2359498912207/10000000000000 : ℚ),(147468682013/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1418318525313/5000000000000 : ℚ),(2836637050627/10000000000000 : ℚ)⟩, ⟨(6897151943803/10000000000000 : ℚ),(1724287985951/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2014089454803/5000000000000 : ℚ),(4028178909607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1463993315423/10000000000000 : ℚ),(45749791107/312500000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2050098172999/10000000000000 : ℚ),(2050098173/10000000000 : ℚ)⟩, ⟨(2292642086927/10000000000000 : ℚ),(143290130433/625000000000 : ℚ)⟩, ⟨(4258830862377/5000000000000 : ℚ),(1703532344951/2000000000000 : ℚ)⟩] }
          { offset := ![(-18237179195337/80000000000000 : ℚ), (-76763134783787/80000000000000 : ℚ), (-7/4 : ℚ), (-32161283225761/80000000000000 : ℚ)]
            slope := ![(60135710320851/80000000000000 : ℚ), (150088517653943/80000000000000 : ℚ), (11/4 : ℚ), (86281360321343/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-355599800946197/1210000000000000 : ℚ), (-693237268007/2000000000000 : ℚ), (-346740446517181/263000000000000 : ℚ)]
            pairSlope := ![(8380884405217/9453125000000 : ℚ), (153599374709/156250000000 : ℚ), (11816286000753/5136718750000 : ℚ)]
            pairLower := ![(911/1856 : ℚ), (17/32 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(129/232 : ℚ), (51/88 : ℚ), (49/52 : ℚ)]
            anchorPowers := ![⟨(162831957101/1250000000000 : ℚ),(1302655656809/10000000000000 : ℚ)⟩, ⟨(5483081055983/10000000000000 : ℚ),(342692565999/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(574308629031/2500000000000 : ℚ),(18377876129/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136672068911/500000000000 : ℚ),(2733441378221/10000000000000 : ℚ)⟩, ⟨(3411102673953/5000000000000 : ℚ),(6822205347907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1960940007303/5000000000000 : ℚ),(3921880014607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(176602207141/1250000000000 : ℚ),(1412817657129/10000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(995404842537/5000000000000 : ℚ),(79632387403/400000000000 : ℚ)⟩, ⟨(557738525929/2500000000000 : ℚ),(2230954103717/10000000000000 : ℚ)⟩, ⟨(8492391854193/10000000000000 : ℚ),(4246195927097/5000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-15924353654029/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (216493861374243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-86257298097847/298000000000000 : ℚ), (-170214493101561/545000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
          pairSlope := ![(83221295572773/93125000000000 : ℚ), (63662712847657/68125000000000 : ℚ), (187968964937/74218750000 : ℚ)]
          pairLower := ![(217/464 : ℚ), (55/112 : ℚ), (237/256 : ℚ)]
          pairUpper := ![(50/87 : ℚ), (51/88 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1170908356913/5000000000000 : ℚ),(2341816713827/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1002286395251/2500000000000 : ℚ),(801829116201/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(256964263601/2000000000000 : ℚ),(642410659003/5000000000000 : ℚ)⟩, ⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(280173491723/1250000000000 : ℚ),(448277586757/2000000000000 : ℚ)⟩, ⟨(2292642086927/10000000000000 : ℚ),(143290130433/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-31915818797391/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (85861715487933/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-429756160487581/1490000000000000 : ℚ), (-339669854204053/1090000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
          pairSlope := ![(20515711915419/23281250000000 : ℚ), (62855709476483/68125000000000 : ℚ), (477735045889/185546875000 : ℚ)]
          pairLower := ![(217/464 : ℚ), (55/112 : ℚ), (237/256 : ℚ)]
          pairUpper := ![(50/87 : ℚ), (51/88 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2279701342669/10000000000000 : ℚ),(227970134267/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3902805249451/10000000000000 : ℚ),(975701312363/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(618457450641/5000000000000 : ℚ),(1236914901283/10000000000000 : ℚ)⟩, ⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(218016602383/1000000000000 : ℚ),(2180166023831/10000000000000 : ℚ)⟩, ⟨(557738525929/2500000000000 : ℚ),(2230954103717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (29/64 : ℚ)
        (.cell
          { offset := ![(-34752916799221/200000000000000 : ℚ), (-177548869388799/200000000000000 : ℚ), (-17/10 : ℚ), (-66703051509909/200000000000000 : ℚ)]
            slope := ![(128455701024501/200000000000000 : ℚ), (358704504264573/200000000000000 : ℚ), (27/10 : ℚ), (193658163852051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13066187841547263/54970000000000000 : ℚ), (-90212106509147/325000000000000 : ℚ), (-2481266234866133/2030000000000000 : ℚ)]
            pairSlope := ![(210916203883/268408203125 : ℚ), (8776187114781/10156250000000 : ℚ), (8717002635237/3964843750000 : ℚ)]
            pairLower := ![(201/448 : ℚ), (453/928 : ℚ), (699/832 : ℚ)]
            pairUpper := ![(5839/11264 : ℚ), (1489/2784 : ℚ), (477/512 : ℚ)]
            anchorPowers := ![⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(5222025570257/10000000000000 : ℚ),(2611012785129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(490463614043/2500000000000 : ℚ),(1961854456173/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(6642676004899/10000000000000 : ℚ),(66426760049/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(896565573389/2500000000000 : ℚ),(3586262293557/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28715654933/250000000000 : ℚ),(1148626197321/10000000000000 : ℚ)⟩, ⟨(288479930871/2000000000000 : ℚ),(360599913589/2500000000000 : ℚ)⟩, ⟨(781025847053/1250000000000 : ℚ),(249928271057/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(5301439041/31250000000 : ℚ),(1696460493121/10000000000000 : ℚ)⟩, ⟨(1845902510207/10000000000000 : ℚ),(14421113361/78125000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩] }
          { offset := ![(-13718227955877/80000000000000 : ℚ), (-72234026793849/80000000000000 : ℚ), (-7/4 : ℚ), (-26649929086407/80000000000000 : ℚ)]
            slope := ![(50169519381421/80000000000000 : ℚ), (144391140693107/80000000000000 : ℚ), (11/4 : ℚ), (76553661517663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1621351535524111/6871250000000000 : ℚ), (-359219062963203/1300000000000000 : ℚ), (-362691893296011/290000000000000 : ℚ)]
            pairSlope := ![(8287157064417/10736328125000 : ℚ), (34577636053329/40625000000000 : ℚ), (3782265422819/1699218750000 : ℚ)]
            pairLower := ![(201/448 : ℚ), (453/928 : ℚ), (699/832 : ℚ)]
            pairUpper := ![(5839/11264 : ℚ), (1489/2784 : ℚ), (477/512 : ℚ)]
            anchorPowers := ![⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(322473333901/625000000000 : ℚ),(5159573342417/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1903566363313/10000000000000 : ℚ),(951783181657/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1640808416967/2500000000000 : ℚ),(6563233667869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1739855943583/5000000000000 : ℚ),(3479711887167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(220701159627/2000000000000 : ℚ),(137938224767/1250000000000 : ℚ)⟩, ⟨(695797918597/5000000000000 : ℚ),(278319167439/2000000000000 : ℚ)⟩, ⟨(387126680253/625000000000 : ℚ),(6194026884049/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20520411003/125000000000 : ℚ),(1641632880241/10000000000000 : ℚ)⟩, ⟨(1789039929761/10000000000000 : ℚ),(894519964881/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-45962384710953/200000000000000 : ℚ), (-188472759464417/200000000000000 : ℚ), (-17/10 : ℚ), (-79679737000381/200000000000000 : ℚ)]
            slope := ![(153178400733831/200000000000000 : ℚ), (372446204965389/200000000000000 : ℚ), (27/10 : ℚ), (216593089359849/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-35458452686953/118750000000000 : ℚ), (-175018162654011/514000000000000 : ℚ), (-591063435613187/470000000000000 : ℚ)]
            pairSlope := ![(6726664952073/7421875000000 : ℚ), (39452529239373/40156250000000 : ℚ), (6161891705099/2753906250000 : ℚ)]
            pairLower := ![(63/128 : ℚ), (981/1856 : ℚ), (1419/1664 : ℚ)]
            pairUpper := ![(197/352 : ℚ), (50/87 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(675917422219/5000000000000 : ℚ),(1351834844439/10000000000000 : ℚ)⟩, ⟨(2771658227417/5000000000000 : ℚ),(1108663290967/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7323505239/31250000000 : ℚ),(2343521676481/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1418318525313/5000000000000 : ℚ),(2836637050627/10000000000000 : ℚ)⟩, ⟨(6897151943803/10000000000000 : ℚ),(1724287985951/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4010983136293/10000000000000 : ℚ),(2005491568147/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(92179125319/625000000000 : ℚ),(294973201021/2000000000000 : ℚ)⟩, ⟨(357582117241/2000000000000 : ℚ),(893955293103/5000000000000 : ℚ)⟩, ⟨(3252434077803/5000000000000 : ℚ),(6504868155607/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2086381000747/10000000000000 : ℚ),(521595250187/2500000000000 : ℚ)⟩, ⟨(280173491723/1250000000000 : ℚ),(448277586757/2000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-18237179195337/80000000000000 : ℚ), (-76763134783787/80000000000000 : ℚ), (-7/4 : ℚ), (-31939485612423/80000000000000 : ℚ)]
            slope := ![(60135710320851/80000000000000 : ℚ), (150088517653943/80000000000000 : ℚ), (11/4 : ℚ), (85902227163291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-282781974910237/950000000000000 : ℚ), (-874435273984233/2570000000000000 : ℚ), (-605091749080331/470000000000000 : ℚ)]
            pairSlope := ![(207348700537/231933593750 : ℚ), (39006937801083/40156250000000 : ℚ), (4993294613957/2203125000000 : ℚ)]
            pairLower := ![(63/128 : ℚ), (981/1856 : ℚ), (1419/1664 : ℚ)]
            pairUpper := ![(197/352 : ℚ), (50/87 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(162831957101/1250000000000 : ℚ),(1302655656809/10000000000000 : ℚ)⟩, ⟨(5483081055983/10000000000000 : ℚ),(342692565999/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2281391829457/10000000000000 : ℚ),(1140695914729/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136672068911/500000000000 : ℚ),(2733441378221/10000000000000 : ℚ)⟩, ⟨(3411102673953/5000000000000 : ℚ),(6822205347907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97616167231/250000000000 : ℚ),(3904646689241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(355876329927/2500000000000 : ℚ),(1423505319709/10000000000000 : ℚ)⟩, ⟨(1731810416921/10000000000000 : ℚ),(865905208461/5000000000000 : ℚ)⟩, ⟨(6453271724981/10000000000000 : ℚ),(3226635862491/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(506675384863/2500000000000 : ℚ),(2026701539453/10000000000000 : ℚ)⟩, ⟨(218016602383/1000000000000 : ℚ),(2180166023831/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-15886643371729/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (216170923240557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-199063191887967/675625000000000 : ℚ), (-147641351008843/482000000000000 : ℚ), (-7896913840843/5195312500000 : ℚ)]
          pairSlope := ![(1908606888111/2111328125000 : ℚ), (69511980310323/75312500000000 : ℚ), (13092226340843/5195312500000 : ℚ)]
          pairLower := ![(421/896 : ℚ), (453/928 : ℚ), (1531/1664 : ℚ)]
          pairUpper := ![(51/88 : ℚ), (50/87 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584067771019/2500000000000 : ℚ),(2336271084077/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(800633049039/2000000000000 : ℚ),(1000791311299/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1301157989207/10000000000000 : ℚ),(162644748651/1250000000000 : ℚ)⟩, ⟨(288479930871/2000000000000 : ℚ),(360599913589/2500000000000 : ℚ)⟩, ⟨(7985811332177/10000000000000 : ℚ),(3992905666089/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2292642086927/10000000000000 : ℚ),(143290130433/625000000000 : ℚ)⟩, ⟨(280173491723/1250000000000 : ℚ),(448277586757/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-31838841375849/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (85729873755361/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-634956101508359/2162000000000000 : ℚ), (-736292286874329/2410000000000000 : ℚ), (-16225336903687/10390625000000 : ℚ)]
          pairSlope := ![(37653713744031/42226562500000 : ℚ), (17151401559333/18828125000000 : ℚ), (26615961903687/10390625000000 : ℚ)]
          pairLower := ![(421/896 : ℚ), (453/928 : ℚ), (1531/1664 : ℚ)]
          pairUpper := ![(51/88 : ℚ), (50/87 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(284275369427/1250000000000 : ℚ),(2274202955417/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155872497737/400000000000 : ℚ),(1948406221713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(125293556491/1000000000000 : ℚ),(1252935564911/10000000000000 : ℚ)⟩, ⟨(695797918597/5000000000000 : ℚ),(278319167439/2000000000000 : ℚ)⟩, ⟨(79526183151/100000000000 : ℚ),(7952618315101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(557738525929/2500000000000 : ℚ),(2230954103717/10000000000000 : ℚ)⟩, ⟨(218016602383/1000000000000 : ℚ),(2180166023831/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (127/128 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (29/64 : ℚ)
        (.cell
          { offset := ![(-34752916799221/200000000000000 : ℚ), (-177548869388799/200000000000000 : ℚ), (-17/10 : ℚ), (-65826589235109/200000000000000 : ℚ)]
            slope := ![(128455701024501/200000000000000 : ℚ), (358704504264573/200000000000000 : ℚ), (27/10 : ℚ), (192052072106739/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-102454135386619197/438605000000000000 : ℚ), (-63013695940692401/227845000000000000 : ℚ), (-1757808220226601/1420000000000000 : ℚ)]
            pairSlope := ![(13312094264469/17133007812500 : ℚ), (613833179421/712015625000 : ℚ), (15732553287/7100000000 : ℚ)]
            pairLower := ![(2503/5600 : ℚ), (2731/5600 : ℚ), (1353/1600 : ℚ)]
            pairUpper := ![(11573/22528 : ℚ), (3007/5632 : ℚ), (299/320 : ℚ)]
            anchorPowers := ![⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(5222025570257/10000000000000 : ℚ),(2611012785129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484019038493/2500000000000 : ℚ),(1936076153973/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(6642676004899/10000000000000 : ℚ),(66426760049/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(889129963457/2500000000000 : ℚ),(3556519853829/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1136937578069/10000000000000 : ℚ),(113693757807/1000000000000 : ℚ)⟩, ⟨(1438669105341/10000000000000 : ℚ),(719334552671/5000000000000 : ℚ)⟩, ⟨(3179436107173/5000000000000 : ℚ),(6358872214347/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20694882517/125000000000 : ℚ),(1655590601361/10000000000000 : ℚ)⟩, ⟨(1837262078991/10000000000000 : ℚ),(114828879937/625000000000 : ℚ)⟩, ⟨(8325441375221/10000000000000 : ℚ),(4162720687611/5000000000000 : ℚ)⟩] }
          { offset := ![(-13718227955877/80000000000000 : ℚ), (-72234026793849/80000000000000 : ℚ), (-7/4 : ℚ), (-26293314221017/80000000000000 : ℚ)]
            slope := ![(50169519381421/80000000000000 : ℚ), (144391140693107/80000000000000 : ℚ), (11/4 : ℚ), (15180035033207/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-152508904631390171/657907500000000000 : ℚ), (-62724872996026759/227845000000000000 : ℚ), (-63345508963/50000000000 : ℚ)]
            pairSlope := ![(1960770593089/2569951171875 : ℚ), (30228724274133/35600781250000 : ℚ), (701215237/312500000 : ℚ)]
            pairLower := ![(2503/5600 : ℚ), (2731/5600 : ℚ), (1353/1600 : ℚ)]
            pairUpper := ![(11573/22528 : ℚ), (3007/5632 : ℚ), (299/320 : ℚ)]
            anchorPowers := ![⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(322473333901/625000000000 : ℚ),(5159573342417/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58690433529/312500000000 : ℚ),(1878093872929/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1640808416967/2500000000000 : ℚ),(6563233667869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862501990523/2500000000000 : ℚ),(3450007962093/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1092069460091/10000000000000 : ℚ),(273017365023/2500000000000 : ℚ)⟩, ⟨(1387930121473/10000000000000 : ℚ),(693965060737/5000000000000 : ℚ)⟩, ⟨(6305782520619/10000000000000 : ℚ),(315289126031/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1601360523231/10000000000000 : ℚ),(50042516351/312500000000 : ℚ)⟩, ⟨(890255478101/5000000000000 : ℚ),(1780510956203/10000000000000 : ℚ)⟩, ⟨(8297233793699/10000000000000 : ℚ),(82972337937/100000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-45962384710953/200000000000000 : ℚ), (-188472759464417/200000000000000 : ℚ), (-17/10 : ℚ), (-15755903602033/40000000000000 : ℚ)]
            slope := ![(153178400733831/200000000000000 : ℚ), (372446204965389/200000000000000 : ℚ), (27/10 : ℚ), (43009821331119/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-111811315155881/380000000000000 : ℚ), (-21860345017997/64400000000000 : ℚ), (-133829910424043/105200000000000 : ℚ)]
            pairSlope := ![(1066096393241/1187500000000 : ℚ), (38541460012/39306640625 : ℚ), (926049072967/410937500000 : ℚ)]
            pairLower := ![(157/320 : ℚ), (169/320 : ℚ), (549/640 : ℚ)]
            pairUpper := ![(391/704 : ℚ), (101/176 : ℚ), (47/50 : ℚ)]
            anchorPowers := ![⟨(675917422219/5000000000000 : ℚ),(1351834844439/10000000000000 : ℚ)⟩, ⟨(2771658227417/5000000000000 : ℚ),(1108663290967/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(579261161839/2500000000000 : ℚ),(2317044647357/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1418318525313/5000000000000 : ℚ),(2836637050627/10000000000000 : ℚ)⟩, ⟨(6897151943803/10000000000000 : ℚ),(1724287985951/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(497798857999/1250000000000 : ℚ),(3982390863993/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1462258383761/10000000000000 : ℚ),(731129191881/5000000000000 : ℚ)⟩, ⟨(891988315309/5000000000000 : ℚ),(1783976630619/10000000000000 : ℚ)⟩, ⟨(1652339971471/2500000000000 : ℚ),(1321871977177/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2043765507347/10000000000000 : ℚ),(510941376837/2500000000000 : ℚ)⟩, ⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(4230729015909/5000000000000 : ℚ),(8461458031819/10000000000000 : ℚ)⟩] }
          { offset := ![(-18237179195337/80000000000000 : ℚ), (-76763134783787/80000000000000 : ℚ), (-7/4 : ℚ), (-31571990538239/80000000000000 : ℚ)]
            slope := ![(60135710320851/80000000000000 : ℚ), (150088517653943/80000000000000 : ℚ), (11/4 : ℚ), (85271929421613/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-222862339881229/760000000000000 : ℚ), (-19502409873651/57500000000000 : ℚ), (-3425874494203171/2630000000000000 : ℚ)]
            pairSlope := ![(2102591599889/2375000000000 : ℚ), (696757491089/718750000000 : ℚ), (375290148431/164375000000 : ℚ)]
            pairLower := ![(157/320 : ℚ), (169/320 : ℚ), (549/640 : ℚ)]
            pairUpper := ![(391/704 : ℚ), (101/176 : ℚ), (47/50 : ℚ)]
            anchorPowers := ![⟨(162831957101/1250000000000 : ℚ),(1302655656809/10000000000000 : ℚ)⟩, ⟨(5483081055983/10000000000000 : ℚ),(342692565999/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2255142181301/10000000000000 : ℚ),(1127571090651/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136672068911/500000000000 : ℚ),(2733441378221/10000000000000 : ℚ)⟩, ⟨(3411102673953/5000000000000 : ℚ),(6822205347907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3875996791891/10000000000000 : ℚ),(968999197973/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1411112385543/10000000000000 : ℚ),(176389048193/1250000000000 : ℚ)⟩, ⟨(863964706509/5000000000000 : ℚ),(1727929413019/10000000000000 : ℚ)⟩, ⟨(6558869935407/10000000000000 : ℚ),(409929370963/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(3100853841/15625000000 : ℚ),(1984546458241/10000000000000 : ℚ)⟩, ⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(4217660338781/5000000000000 : ℚ),(8435320677563/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-15624245187901/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (213915918046851/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3787867991956903/13126000000000000 : ℚ), (-3241670036012099/10618000000000000 : ℚ), (-588965325083/385937500000 : ℚ)]
          pairSlope := ![(36584223516379/41018750000000 : ℚ), (61121827617081/66362500000000 : ℚ), (974902825083/385937500000 : ℚ)]
          pairLower := ![(2617/5600 : ℚ), (2731/5600 : ℚ), (2953/3200 : ℚ)]
          pairUpper := ![(101/176 : ℚ), (101/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1148841557933/5000000000000 : ℚ),(2297683115867/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(990351472439/2500000000000 : ℚ),(3961405889757/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(64110975127/500000000000 : ℚ),(1282219502541/10000000000000 : ℚ)⟩, ⟨(1438669105341/10000000000000 : ℚ),(719334552671/5000000000000 : ℚ)⟩, ⟨(8050194349833/10000000000000 : ℚ),(4025097174917/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-31303306106797/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (84809414166763/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9435522772205597/32815000000000000 : ℚ), (-4041327664886573/13272500000000000 : ℚ), (-302549772691/192968750000 : ℚ)]
          pairSlope := ![(72145672277371/82037500000000 : ℚ), (30160531256163/33181250000000 : ℚ), (495518522691/192968750000 : ℚ)]
          pairLower := ![(2617/5600 : ℚ), (2731/5600 : ℚ), (2953/3200 : ℚ)]
          pairUpper := ![(101/176 : ℚ), (101/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1117975218099/5000000000000 : ℚ),(2235950436199/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240935835701/625000000000 : ℚ),(3854973371217/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(154295470111/1250000000000 : ℚ),(1234363760889/10000000000000 : ℚ)⟩, ⟨(1387930121473/10000000000000 : ℚ),(693965060737/5000000000000 : ℚ)⟩, ⟨(1603585181847/2000000000000 : ℚ),(2004481477309/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (29/64 : ℚ)
        (.cell
          { offset := ![(-34752916799221/200000000000000 : ℚ), (-177548869388799/200000000000000 : ℚ), (-17/10 : ℚ), (-65072883586513/200000000000000 : ℚ)]
            slope := ![(128455701024501/200000000000000 : ℚ), (358704504264573/200000000000000 : ℚ), (27/10 : ℚ), (190664583933303/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6757551640618229/29130000000000000 : ℚ), (-672727119599133/2455000000000000 : ℚ), (-411129388284807/331250000000000 : ℚ)]
            pairSlope := ![(550045072621/711181640625 : ℚ), (4109030798323/4794921875000 : ℚ), (45941680059317/20703125000000 : ℚ)]
            pairLower := ![(629/1408 : ℚ), (343/704 : ℚ), (2661/3136 : ℚ)]
            pairUpper := ![(23041/45056 : ℚ), (5979/11264 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(5222025570257/10000000000000 : ℚ),(2611012785129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(956954170389/5000000000000 : ℚ),(1913908340779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(6642676004899/10000000000000 : ℚ),(66426760049/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1765412814197/5000000000000 : ℚ),(706165125679/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(567674752213/5000000000000 : ℚ),(1135349504427/10000000000000 : ℚ)⟩, ⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(6418090186217/10000000000000 : ℚ),(3209045093109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(102211904971/625000000000 : ℚ),(1635390479537/10000000000000 : ℚ)⟩, ⟨(180853518089/1000000000000 : ℚ),(1808535180891/10000000000000 : ℚ)⟩, ⟨(8293260800883/10000000000000 : ℚ),(2073315200221/2500000000000 : ℚ)⟩] }
          { offset := ![(-13718227955877/80000000000000 : ℚ), (-72234026793849/80000000000000 : ℚ), (-7/4 : ℚ), (-25986716826641/80000000000000 : ℚ)]
            slope := ![(50169519381421/80000000000000 : ℚ), (144391140693107/80000000000000 : ℚ), (11/4 : ℚ), (120537221673/128000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-223503402082359/971000000000000 : ℚ), (-334762970927381/1227500000000000 : ℚ), (-841569412231897/662500000000000 : ℚ)]
            pairSlope := ![(1800137808557/2370605468750 : ℚ), (505790825793/599365234375 : ℚ), (93049569312357/41406250000000 : ℚ)]
            pairLower := ![(629/1408 : ℚ), (343/704 : ℚ), (2661/3136 : ℚ)]
            pairUpper := ![(23041/45056 : ℚ), (5979/11264 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(322473333901/625000000000 : ℚ),(5159573342417/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(464048514761/2500000000000 : ℚ),(371238811809/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1640808416967/2500000000000 : ℚ),(6563233667869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3424352888437/10000000000000 : ℚ),(1712176444219/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8724126641/80000000000 : ℚ),(545257915063/5000000000000 : ℚ)⟩, ⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(1591399675447/2500000000000 : ℚ),(6365598701789/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(790731252593/5000000000000 : ℚ),(1581462505187/10000000000000 : ℚ)⟩, ⟨(1752159981211/10000000000000 : ℚ),(438039995303/2500000000000 : ℚ)⟩, ⟨(8264569504081/10000000000000 : ℚ),(4132284752041/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-45962384710953/200000000000000 : ℚ), (-188472759464417/200000000000000 : ℚ), (-17/10 : ℚ), (-78004530608799/200000000000000 : ℚ)]
            slope := ![(153178400733831/200000000000000 : ℚ), (372446204965389/200000000000000 : ℚ), (27/10 : ℚ), (213714669436101/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-517772179702249/1770000000000000 : ℚ), (-205444743416287/610000000000000 : ℚ), (-1565292920316169/1227500000000000 : ℚ)]
            pairSlope := ![(3091663288219/3457031250000 : ℚ), (4649171476103/4765625000000 : ℚ), (86558495642773/38359375000000 : ℚ)]
            pairLower := ![(1381/2816 : ℚ), (743/1408 : ℚ), (771/896 : ℚ)]
            pairUpper := ![(779/1408 : ℚ), (201/352 : ℚ), (46/49 : ℚ)]
            anchorPowers := ![⟨(675917422219/5000000000000 : ℚ),(1351834844439/10000000000000 : ℚ)⟩, ⟨(2771658227417/5000000000000 : ℚ),(1108663290967/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2294250900257/10000000000000 : ℚ),(1147125450129/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1418318525313/5000000000000 : ℚ),(2836637050627/10000000000000 : ℚ)⟩, ⟨(6897151943803/10000000000000 : ℚ),(1724287985951/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3957679063631/10000000000000 : ℚ),(247354941477/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91284027521/625000000000 : ℚ),(1460544440337/10000000000000 : ℚ)⟩, ⟨(1780092740931/10000000000000 : ℚ),(445023185233/2500000000000 : ℚ)⟩, ⟨(3332615416311/5000000000000 : ℚ),(6665230832623/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1011332519097/5000000000000 : ℚ),(404533007639/2000000000000 : ℚ)⟩, ⟨(275343086663/1250000000000 : ℚ),(440548938661/2000000000000 : ℚ)⟩, ⟨(8431730743699/10000000000000 : ℚ),(84317307437/100000000000 : ℚ)⟩] }
          { offset := ![(-18237179195337/80000000000000 : ℚ), (-76763134783787/80000000000000 : ℚ), (-7/4 : ℚ), (-6251136165027/16000000000000 : ℚ)]
            slope := ![(60135710320851/80000000000000 : ℚ), (150088517653943/80000000000000 : ℚ), (11/4 : ℚ), (84727281302477/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-515953542345557/1770000000000000 : ℚ), (-205248304105403/610000000000000 : ℚ), (-6411373827857693/4910000000000000 : ℚ)]
            pairSlope := ![(1524193492723/1728515625000 : ℚ), (4595694581467/4765625000000 : ℚ), (2740619258181/1198730468750 : ℚ)]
            pairLower := ![(1381/2816 : ℚ), (743/1408 : ℚ), (771/896 : ℚ)]
            pairUpper := ![(779/1408 : ℚ), (201/352 : ℚ), (46/49 : ℚ)]
            anchorPowers := ![⟨(162831957101/1250000000000 : ℚ),(1302655656809/10000000000000 : ℚ)⟩, ⟨(5483081055983/10000000000000 : ℚ),(342692565999/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446509726073/2000000000000 : ℚ),(1116274315183/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136672068911/500000000000 : ℚ),(2733441378221/10000000000000 : ℚ)⟩, ⟨(3411102673953/5000000000000 : ℚ),(6822205347907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3851240059203/10000000000000 : ℚ),(962810014801/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(704713890087/5000000000000 : ℚ),(56377111207/400000000000 : ℚ)⟩, ⟨(1724097956587/10000000000000 : ℚ),(431024489147/2500000000000 : ℚ)⟩, ⟨(826918153289/1250000000000 : ℚ),(6615345226313/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(981839979673/5000000000000 : ℚ),(1963679959347/10000000000000 : ℚ)⟩, ⟨(535472093271/2500000000000 : ℚ),(428377674617/2000000000000 : ℚ)⟩, ⟨(210128434873/250000000000 : ℚ),(8405137394921/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-77192498077503/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (212311165897899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-838931240897147/2930000000000000 : ℚ), (-178676685351419/590000000000000 : ℚ), (-354691636231/231933593750 : ℚ)]
          pairSlope := ![(10154035943029/11445312500000 : ℚ), (8445335434877/9218750000000 : ℚ), (586625229981/231933593750 : ℚ)]
          pairLower := ![(1315/2816 : ℚ), (343/704 : ℚ), (5797/6272 : ℚ)]
          pairUpper := ![(201/352 : ℚ), (201/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2270367590513/10000000000000 : ℚ),(1135183795257/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491461032171/1250000000000 : ℚ),(3931688257369/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(255930103333/2000000000000 : ℚ),(639825258333/5000000000000 : ℚ)⟩, ⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(8084489044959/10000000000000 : ℚ),(50528056531/62500000000 : ℚ)⟩]
          upperPowers := ![⟨(275343086663/1250000000000 : ℚ),(440548938661/2000000000000 : ℚ)⟩, ⟨(275343086663/1250000000000 : ℚ),(440548938661/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-30924313649219/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (84154551815939/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-835776603812191/2930000000000000 : ℚ), (-178174244589139/590000000000000 : ℚ), (-58307489600029/37109375000000 : ℚ)]
          pairSlope := ![(5005239075991/5722656250000 : ℚ), (8333338916947/9218750000000 : ℚ), (95416864600029/37109375000000 : ℚ)]
          pairLower := ![(1315/2816 : ℚ), (343/704 : ℚ), (5797/6272 : ℚ)]
          pairUpper := ![(201/352 : ℚ), (201/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2208879546371/10000000000000 : ℚ),(552219886593/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(956301725181/2500000000000 : ℚ),(153008276029/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(615922452361/5000000000000 : ℚ),(1231844904723/10000000000000 : ℚ)⟩, ⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(4026358524489/5000000000000 : ℚ),(8052717048979/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(535472093271/2500000000000 : ℚ),(428377674617/2000000000000 : ℚ)⟩, ⟨(535472093271/2500000000000 : ℚ),(428377674617/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,5/16,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,0,5/16,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,0,5/16,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart057
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1/4,0] : Fin 4 → ℝ) i) ((![3/4,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![31/32,1,-1/16,3/4] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![15/16,0,5/16,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart033.checkedPacket, HlawkaHalfFarEta12CoverPart045.checkedPacket, HlawkaHalfFarEta12CoverPart057.checkedPacket⟩

#print axioms solution
