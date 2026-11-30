-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_000
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:39:06.778659+00:00
-- url     : https://prove2.me/submissions/dbb3b2c8-fe6e-4ac0-8b30-206f5d48045b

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
namespace HlawkaHalfFarEta12CoverPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (-5/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.split 1 (1/16 : ℚ)
          (.cell
            { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-49532640385989/200000000000000 : ℚ)]
              slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (160565975116911/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-2735331054319/5312500000000 : ℚ), (-38657113292857173/74890000000000000 : ℚ), (-1346486279607931/1947500000000000 : ℚ)]
              pairSlope := ![(-8047831054319/5312500000000 : ℚ), (6161291121278579/4680625000000000 : ℚ), (9514719367571/6085937500000 : ℚ)]
              pairLower := ![(-1 : ℚ), (89/169 : ℚ), (49/80 : ℚ)]
              pairUpper := ![(-11/28 : ℚ), (137/176 : ℚ), (587/704 : ℚ)]
              anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(364210591073/2500000000000 : ℚ),(1456842364293/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1486721991823/5000000000000 : ℚ),(2973443983647/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885174551949/5000000000000 : ℚ),(1770349103899/10000000000000 : ℚ)⟩, ⟨(2661867606859/10000000000000 : ℚ),(133093380343/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩, ⟨(6121765558703/10000000000000 : ℚ),(382610347419/625000000000 : ℚ)⟩] }
            { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-19681048780523/80000000000000 : ℚ)]
              slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (63123356254057/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-11069515240159/21250000000000 : ℚ), (-38959142135602587/74890000000000000 : ℚ), (-5455705709385009/7790000000000000 : ℚ)]
              pairSlope := ![(-32319515240159/21250000000000 : ℚ), (614748559211787/468062500000000 : ℚ), (19079321204273/12171875000000 : ℚ)]
              pairLower := ![(-1 : ℚ), (89/169 : ℚ), (49/80 : ℚ)]
              pairUpper := ![(-11/28 : ℚ), (137/176 : ℚ), (587/704 : ℚ)]
              anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1405789198607/10000000000000 : ℚ),(87861824913/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2869243466093/10000000000000 : ℚ),(1434621733047/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(428621635649/2500000000000 : ℚ),(1714486542597/10000000000000 : ℚ)⟩, ⟨(649354365433/2500000000000 : ℚ),(2597417461733/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩, ⟨(3033192476709/5000000000000 : ℚ),(6066384953419/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-34925925003961/200000000000000 : ℚ)]
              slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (128857967953119/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-604581990211/1257812500000 : ℚ), (-1142267433053133/2374000000000000 : ℚ), (-229302227862373/446000000000000 : ℚ)]
              pairSlope := ![(-1862394490211/1257812500000 : ℚ), (938362632532101/741875000000000 : ℚ), (36619381864043/27875000000000 : ℚ)]
              pairLower := ![(-1 : ℚ), (41/81 : ℚ), (21/40 : ℚ)]
              pairUpper := ![(-95/256 : ℚ), (43/56 : ℚ), (137/176 : ℚ)]
              anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20544661767/200000000000 : ℚ),(1027233088351/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1193129332899/5000000000000 : ℚ),(2386258665799/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397692014713/2500000000000 : ℚ),(1590768058853/10000000000000 : ℚ)⟩, ⟨(877809190533/5000000000000 : ℚ),(1755618381067/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(2450344580629/5000000000000 : ℚ),(4900689161259/10000000000000 : ℚ)⟩, ⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩] }
            { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-13787788403757/80000000000000 : ℚ)]
              slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (50331256608677/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-764045177851/1572265625000 : ℚ), (-1149830619932409/2374000000000000 : ℚ), (-577699662341347/1115000000000000 : ℚ)]
              pairSlope := ![(-2336310802851/1572265625000 : ℚ), (467614090861911/370937500000000 : ℚ), (36535472977729/27875000000000 : ℚ)]
              pairLower := ![(-1 : ℚ), (41/81 : ℚ), (21/40 : ℚ)]
              pairUpper := ![(-95/256 : ℚ), (43/56 : ℚ), (137/176 : ℚ)]
              anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492421014419/5000000000000 : ℚ),(984842028839/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2287784391303/10000000000000 : ℚ),(285973048913/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9609522797/62500000000 : ℚ),(1537523647521/10000000000000 : ℚ)⟩, ⟨(1699957580187/10000000000000 : ℚ),(424989395047/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩, ⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-61733188157413/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (184443458367789/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5152713994527/55625000000000 : ℚ), (-19038103591499939/38810000000000000 : ℚ), (-1743330377796827/2160000000000000 : ℚ)]
            pairSlope := ![(-2838948087323/3476562500000 : ℚ), (3113051568080157/2425625000000000 : ℚ), (23310422656037/13500000000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (41/81 : ℚ), (103/160 : ℚ)]
            pairUpper := ![(-15/128 : ℚ), (137/176 : ℚ), (313/352 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(453920501157/2500000000000 : ℚ),(1815682004629/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3415619599403/10000000000000 : ℚ),(853904899851/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(397692014713/2500000000000 : ℚ),(1590768058853/10000000000000 : ℚ)⟩, ⟨(1522322119849/5000000000000 : ℚ),(3044644239699/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(30618187721/10000000000000 : ℚ),(15309093861/5000000000000 : ℚ)⟩, ⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩, ⟨(455181431527/625000000000 : ℚ),(7282902904433/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-24628975094301/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (72806590277597/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-81882731628823/890000000000000 : ℚ), (-3834452851097259/7762000000000000 : ℚ), (-3542140768049293/4320000000000000 : ℚ)]
            pairSlope := ![(-1405512394769/1738281250000 : ℚ), (1552050972601173/1212812500000000 : ℚ), (46881341182027/27000000000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (41/81 : ℚ), (103/160 : ℚ)]
            pairUpper := ![(-15/128 : ℚ), (137/176 : ℚ), (313/352 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(879606253367/5000000000000 : ℚ),(351842501347/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3309390467163/10000000000000 : ℚ),(827347616791/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(9609522797/62500000000 : ℚ),(1537523647521/10000000000000 : ℚ)⟩, ⟨(2978327253933/10000000000000 : ℚ),(1489163626967/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6876438363/2500000000000 : ℚ),(27505753453/10000000000000 : ℚ)⟩, ⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩, ⟨(724026736139/1000000000000 : ℚ),(7240267361391/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-18657017120841/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (86827947885333/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1430153939303/3296875000000 : ℚ), (-1827334306920753/4392500000000000 : ℚ), (-727416690260697/2626000000000000 : ℚ)]
            pairSlope := ![(-4727028939303/3296875000000 : ℚ), (64350903320509/54906250000000 : ℚ), (19680482390591/20515625000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (17/37 : ℚ), (7/20 : ℚ)]
            pairUpper := ![(-109/320 : ℚ), (121/160 : ℚ), (509/704 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54873579767/1000000000000 : ℚ),(548735797671/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1607924960839/10000000000000 : ℚ),(40198124021/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1224806359723/10000000000000 : ℚ),(306201589931/2500000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(545942121393/10000000000000 : ℚ),(272971060697/5000000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩, ⟨(1041434213871/2500000000000 : ℚ),(833147371097/2000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-7280248516209/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (6704607049767/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2888928618171/6593750000000 : ℚ), (-1835252009771773/4392500000000000 : ℚ), (-3630983937453893/13130000000000000 : ℚ)]
            pairSlope := ![(-9482678618171/6593750000000 : ℚ), (64008085214813/54906250000000 : ℚ), (38954322388289/41031250000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (17/37 : ℚ), (7/20 : ℚ)]
            pairUpper := ![(-109/320 : ℚ), (121/160 : ℚ), (509/704 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130004437789/2500000000000 : ℚ),(520017751157/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380943582373/2500000000000 : ℚ),(1523774329493/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1178093588923/10000000000000 : ℚ),(294523397231/2500000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(129330345457/2500000000000 : ℚ),(517321381829/10000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩, ⟨(4098727907373/10000000000000 : ℚ),(2049363953687/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-7715158201751/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (137179890596061/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1631860442972933/43690000000000000 : ℚ), (-1827334306920753/4392500000000000 : ℚ), (-34600228328907/65000000000000 : ℚ)]
            pairSlope := ![(-91683244606317/136531250000000 : ℚ), (64350903320509/54906250000000 : ℚ), (22646457057741/16656250000000 : ℚ)]
            pairLower := ![(-59/78 : ℚ), (17/37 : ℚ), (41/80 : ℚ)]
            pairUpper := ![(-9/160 : ℚ), (121/160 : ℚ), (287/352 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1134582088491/10000000000000 : ℚ),(283645522123/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2540368344371/10000000000000 : ℚ),(635092086093/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2352962515061/5000000000000 : ℚ),(4705925030123/10000000000000 : ℚ)⟩, ⟨(1224806359723/10000000000000 : ℚ),(306201589931/2500000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(1055044629/2500000000000 : ℚ),(4220178517/10000000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩, ⟨(5762566229411/10000000000000 : ℚ),(1440641557353/2500000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-15256711022963/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (53680473096767/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-23700496757041/642500000000000 : ℚ), (-1835252009771773/4392500000000000 : ℚ), (-69805518557423/130000000000000 : ℚ)]
            pairSlope := ![(-10637912550447/16062500000000 : ℚ), (64008085214813/54906250000000 : ℚ), (45243972634113/33312500000000 : ℚ)]
            pairLower := ![(-59/78 : ℚ), (17/37 : ℚ), (41/80 : ℚ)]
            pairUpper := ![(-9/160 : ℚ), (121/160 : ℚ), (287/352 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1089765073067/10000000000000 : ℚ),(272441268267/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1220010752199/5000000000000 : ℚ),(2440021504399/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4640693379627/10000000000000 : ℚ),(1160173344907/2500000000000 : ℚ)⟩, ⟨(1178093588923/10000000000000 : ℚ),(294523397231/2500000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1827287793/5000000000000 : ℚ),(3654575587/10000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩, ⟨(5704044322113/10000000000000 : ℚ),(2852022161057/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-16100905663477/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (79134950986227/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2448996511483/4296875000000 : ℚ), (-1135830740854617/5657500000000000 : ℚ), (-525229204857097/1015000000000000 : ℚ)]
            pairSlope := ![(-6745871511483/4296875000000 : ℚ), (1096253465621523/1414375000000000 : ℚ), (4258941576877/3171875000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (13/41 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(-41/96 : ℚ), (111/176 : ℚ), (523/640 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118389012231/2500000000000 : ℚ),(18942241957/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14654620553/100000000000 : ℚ),(1465462055301/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(720158097521/2500000000000 : ℚ),(576126478017/2000000000000 : ℚ)⟩, ⟨(2898936046779/5000000000000 : ℚ),(5797872093559/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-6265695202449/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (30469624297431/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9921613973899/17187500000000 : ℚ), (-17607172947977/88398437500000 : ℚ), (-18262774350421/35000000000000 : ℚ)]
            pairSlope := ![(-27109113973899/17187500000000 : ℚ), (538989130270173/707187500000000 : ℚ), (146659721741/109375000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (13/41 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(-41/96 : ℚ), (111/176 : ℚ), (523/640 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111887414329/2500000000000 : ℚ),(447549657317/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138498292261/1000000000000 : ℚ),(1384982922611/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(2814999714717/10000000000000 : ℚ),(1407499857359/5000000000000 : ℚ)⟩, ⟨(2869820412121/5000000000000 : ℚ),(5739640824243/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-27169848120061/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (22002570532953/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-158223546696141/745000000000000 : ℚ), (-1135830740854617/5657500000000000 : ℚ), (-618176875573517/810000000000000 : ℚ)]
            pairSlope := ![(-18782537103201/18625000000000 : ℚ), (1096253465621523/1414375000000000 : ℚ), (528672403361/316406250000 : ℚ)]
            pairLower := ![(-17/20 : ℚ), (13/41 : ℚ), (5/8 : ℚ)]
            pairUpper := ![(-11/48 : ℚ), (111/176 : ℚ), (281/320 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39955659/500000000 : ℚ),(799113180001/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2037275049347/10000000000000 : ℚ),(509318762337/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(93622215323/5000000000000 : ℚ),(187244430647/10000000000000 : ℚ)⟩, ⟨(720158097521/2500000000000 : ℚ),(576126478017/2000000000000 : ℚ)⟩, ⟨(704047761953/1000000000000 : ℚ),(7040477619531/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-427045600493/3200000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (42771086099313/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4942025908649/23281250000000 : ℚ), (-17607172947977/88398437500000 : ℚ), (-209134367435911/270000000000000 : ℚ)]
            pairSlope := ![(-9332938189209/9312500000000 : ℚ), (538989130270173/707187500000000 : ℚ), (1416355816187/843750000000 : ℚ)]
            pairLower := ![(-17/20 : ℚ), (13/41 : ℚ), (5/8 : ℚ)]
            pairUpper := ![(-11/48 : ℚ), (111/176 : ℚ), (281/320 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15251628589/200000000000 : ℚ),(762581429451/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1944140277241/10000000000000 : ℚ),(972070138621/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34789363021/2000000000000 : ℚ),(86973407553/5000000000000 : ℚ)⟩, ⟨(2814999714717/10000000000000 : ℚ),(1407499857359/5000000000000 : ℚ)⟩, ⟨(6994874700467/10000000000000 : ℚ),(1748718675117/2500000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-1969262163959/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (11612455809597/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-567639142159/2998046875000 : ℚ), (-190841740687887/1291250000000000 : ℚ), (-5579010276855429/18190000000000000 : ℚ)]
          pairSlope := ![(-3565686017159/2998046875000 : ℚ), (1717333885426257/2582500000000000 : ℚ), (15271220180829/14210937500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (5/19 : ℚ), (1/3 : ℚ)]
          pairUpper := ![(-61/368 : ℚ), (97/162 : ℚ), (1033/1280 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(289597377051/10000000000000 : ℚ),(72399344263/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1075227389777/10000000000000 : ℚ),(537613694889/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(78091082687/10000000000000 : ℚ),(1220173167/156250000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(5605365678911/10000000000000 : ℚ),(87583838733/156250000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-3796971829039/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (22153263587521/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-36483263775289/191875000000000 : ℚ), (-94234853470403/645625000000000 : ℚ), (-5587806294546673/18190000000000000 : ℚ)]
          pairSlope := ![(-228358263775289/191875000000000 : ℚ), (1682070056641413/2582500000000000 : ℚ), (15174492729897/14210937500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (5/19 : ℚ), (1/3 : ℚ)]
          pairUpper := ![(-61/368 : ℚ), (97/162 : ℚ), (1033/1280 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(271212273501/10000000000000 : ℚ),(135606136751/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201393305341/2000000000000 : ℚ),(503483263353/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4461239741/625000000000 : ℚ),(71379835857/10000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(5545599062911/10000000000000 : ℚ),(43324992679/78125000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 0 (1/8 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 0 (1/8 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 1 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-83872073383323/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (223700072534631/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10962865082457/310000000000000 : ℚ), (-1692148449871837/2450000000000000 : ℚ), (-21913313308659/25712890625000 : ℚ)]
            pairSlope := ![(-9810691525439/19375000000000 : ℚ), (477878372646389/306250000000000 : ℚ), (9100691782787/5142578125000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (8/13 : ℚ), (877/1280 : ℚ)]
            pairUpper := ![(-1/14 : ℚ), (73/88 : ℚ), (307/352 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2466825687743/10000000000000 : ℚ),(38544151371/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2071296967913/5000000000000 : ℚ),(4142593935827/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1347925588859/5000000000000 : ℚ),(2695851177719/10000000000000 : ℚ)⟩, ⟨(3602732224059/10000000000000 : ℚ),(180136611203/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩, ⟨(6912074690527/10000000000000 : ℚ),(216002334079/312500000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-33651916508137/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (17761038121981/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5368251211699/155000000000000 : ℚ), (-342794942088273/490000000000000 : ℚ), (-11406647885329983/13165000000000000 : ℚ)]
            pairSlope := ![(-19171305446503/38750000000000 : ℚ), (95818848020753/61250000000000 : ℚ), (7325344952937/4114062500000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (8/13 : ℚ), (877/1280 : ℚ)]
            pairUpper := ![(-1/14 : ℚ), (73/88 : ℚ), (307/352 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(300463540251/1250000000000 : ℚ),(2403708322009/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4036599573177/10000000000000 : ℚ),(2018299786589/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1315598136719/5000000000000 : ℚ),(2631196273439/10000000000000 : ℚ)⟩, ⟨(1767630430681/5000000000000 : ℚ),(3535260861363/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩, ⟨(6864963112697/10000000000000 : ℚ),(3432481556349/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-67119812755981/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (194419122814773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19364801562741/730000000000000 : ℚ), (-829953997243029/1262500000000000 : ℚ), (-5224092022249083/7585000000000000 : ℚ)]
            pairSlope := ![(-2807187302821/5703125000000 : ℚ), (1914028366871439/1262500000000000 : ℚ), (9232894828443/5925781250000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (97/162 : ℚ), (393/640 : ℚ)]
            pairUpper := ![(-7/128 : ℚ), (23/28 : ℚ), (73/88 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49352803497/250000000000 : ℚ),(1974112139881/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3600354126199/10000000000000 : ℚ),(18001770631/50000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(2680241678189/10000000000000 : ℚ),(268024167819/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3911089821/10000000000000 : ℚ),(1955544911/5000000000000 : ℚ)⟩, ⟨(117589479577/200000000000 : ℚ),(5879473978851/10000000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-26819531366219/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (76863336117403/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18950079181589/730000000000000 : ℚ), (-1679884084984717/2525000000000000 : ℚ), (-5291239319356631/7585000000000000 : ℚ)]
            pairSlope := ![(-548485021427/1140625000000 : ℚ), (958671716439213/631250000000000 : ℚ), (18512041928127/11851562500000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (97/162 : ℚ), (393/640 : ℚ)]
            pairUpper := ![(-7/128 : ℚ), (23/28 : ℚ), (73/88 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1915680811871/10000000000000 : ℚ),(59865025371/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(436723500667/1250000000000 : ℚ),(3493788005337/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(2615679839679/10000000000000 : ℚ),(8173999499/31250000000 : ℚ)⟩]
            upperPowers := ![⟨(3382144771/10000000000000 : ℚ),(845536193/2500000000000 : ℚ)⟩, ⟨(1164385955667/2000000000000 : ℚ),(181935305573/312500000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-21795618808563/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (263796335258697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(83458207233679/2650000000000000 : ℚ), (-8457242134561827/10805000000000000 : ℚ), (-7533883821563797/7794000000000000 : ℚ)]
            pairSlope := ![(-1949550354199/10351562500000 : ℚ), (564350162311089/337656250000000 : ℚ), (291690124135949/152226562500000 : ℚ)]
            pairLower := ![(-101/224 : ℚ), (109/161 : ℚ), (1285/1792 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (73/88 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3205238060081/10000000000000 : ℚ),(1602619030041/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977023463921/2000000000000 : ℚ),(2442558659803/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(582060414239/5000000000000 : ℚ),(1164120828479/10000000000000 : ℚ)⟩, ⟨(3488363062169/10000000000000 : ℚ),(348836306217/1000000000000 : ℚ)⟩, ⟨(4074045080829/10000000000000 : ℚ),(407404508083/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩, ⟨(3931114255583/5000000000000 : ℚ),(7862228511167/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-43937727533879/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (105231786536371/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(79649419527/2650000000000 : ℚ), (-8583857708972127/10805000000000000 : ℚ), (-38387032265451647/38970000000000000 : ℚ)]
            pairSlope := ![(-300512010239/1656250000000 : ℚ), (566834315547577/337656250000000 : ℚ), (58834605317719/30445312500000 : ℚ)]
            pairLower := ![(-101/224 : ℚ), (109/161 : ℚ), (1285/1792 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (73/88 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3138409109561/10000000000000 : ℚ),(1569204554781/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239163151219/500000000000 : ℚ),(4783263024381/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1118669319889/10000000000000 : ℚ),(111866931989/1000000000000 : ℚ)⟩, ⟨(3420989256097/10000000000000 : ℚ),(1710494628049/5000000000000 : ℚ)⟩, ⟨(4006859243673/10000000000000 : ℚ),(2003429621837/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩, ⟨(978411020051/1250000000000 : ℚ),(7827288160409/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-85937882281483/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (227153582224461/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2384507519925673/102870000000000000 : ℚ), (-731009213371/1210937500000 : ℚ), (-250357187480577/263750000000000 : ℚ)]
            pairSlope := ![(-92695824296603/401835937500000 : ℚ), (22108407082839/15500000000000 : ℚ), (3319522811143/1751464843750 : ℚ)]
            pairLower := ![(-121/256 : ℚ), (97/162 : ℚ), (1819/2560 : ℚ)]
            pairUpper := ![(53/568 : ℚ), (17/22 : ℚ), (51/56 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2527584772983/10000000000000 : ℚ),(315948096623/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4206547818971/10000000000000 : ℚ),(1051636954743/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1322125231827/10000000000000 : ℚ),(330531307957/2500000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(3974663632671/10000000000000 : ℚ),(124208238521/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(8275120867/5000000000000 : ℚ),(3310048347/2000000000000 : ℚ)⟩, ⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(7768403988263/10000000000000 : ℚ),(971050498533/1250000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-6899263891847/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (90216818176023/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(381023902676591/17145000000000000 : ℚ), (-1890542433376299/3100000000000000 : ℚ), (-2040352716553467/2110000000000000 : ℚ)]
            pairSlope := ![(-7447919193359/33486328125000 : ℚ), (2210429591561367/1550000000000000 : ℚ), (66934560889/35029296875 : ℚ)]
            pairLower := ![(-121/256 : ℚ), (97/162 : ℚ), (1819/2560 : ℚ)]
            pairUpper := ![(53/568 : ℚ), (17/22 : ℚ), (51/56 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492804563703/2000000000000 : ℚ),(616005704629/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2050382231273/5000000000000 : ℚ),(4100764462547/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1273502681521/10000000000000 : ℚ),(636751340761/5000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(1953664667051/5000000000000 : ℚ),(3907329334103/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14699437573/10000000000000 : ℚ),(7349718787/5000000000000 : ℚ)⟩, ⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(3866080692451/5000000000000 : ℚ),(7732161384903/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-46222231852137/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (153723084373611/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-147043949657/10000000000000 : ℚ), (-17721834200639/29800000000000 : ℚ), (-5051641990981529/11090000000000000 : ℚ)]
          pairSlope := ![(-29581423423/62500000000 : ℚ), (66794628847107/46562500000000 : ℚ), (1347546466563/1083007812500 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (83/148 : ℚ), (151/320 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (13/16 : ℚ), (277/352 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679738703707/5000000000000 : ℚ),(271895481483/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355840473087/1250000000000 : ℚ),(2846723784697/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(658116562421/5000000000000 : ℚ),(1316233124843/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2618184150149/5000000000000 : ℚ),(5236368300299/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-18342197420929/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (60355846313389/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2731290563487/190000000000000 : ℚ), (-179056428932137/298000000000000 : ℚ), (-1270608784279733/2772500000000000 : ℚ)]
          pairSlope := ![(-1372540708743/2968750000000 : ℚ), (66810226507981/46562500000000 : ℚ), (4296913430733/3465625000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (83/148 : ℚ), (151/320 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (13/16 : ℚ), (277/352 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327539239659/2500000000000 : ℚ),(1310156958637/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2743447559699/10000000000000 : ℚ),(27434475597/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(1267722401521/10000000000000 : ℚ),(633861200761/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(5174007338551/10000000000000 : ℚ),(646750917319/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-71435715267353/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (202199320599489/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(22564760556861/590000000000000 : ℚ), (-17721834200639/29800000000000 : ℚ), (-25272806893860389/35770000000000000 : ℚ)]
          pairSlope := ![(-2689757112669/18437500000000 : ℚ), (66794628847107/46562500000000 : ℚ), (8910192817669/5589062500000 : ℚ)]
          pairLower := ![(-41/96 : ℚ), (83/148 : ℚ), (773/1280 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (13/16 : ℚ), (151/176 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1050525224519/5000000000000 : ℚ),(2101050449039/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3744431862953/10000000000000 : ℚ),(1872215931477/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(2562227661847/10000000000000 : ℚ),(320278457731/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3306157653121/5000000000000 : ℚ),(6612315306243/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-28577026899579/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (80031533840027/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2145243580513/59000000000000 : ℚ), (-179056428932137/298000000000000 : ℚ), (-12807252823659383/17885000000000000 : ℚ)]
          pairSlope := ![(-2590365076209/18437500000000 : ℚ), (66810226507981/46562500000000 : ℚ), (44697761056047/27945312500000 : ℚ)]
          pairLower := ![(-41/96 : ℚ), (83/148 : ℚ), (773/1280 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (13/16 : ℚ), (151/176 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2041216207111/10000000000000 : ℚ),(255152025889/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(454724624091/1250000000000 : ℚ),(3637796992729/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(624606069961/2500000000000 : ℚ),(499684855969/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(6561857103121/10000000000000 : ℚ),(3280928551561/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-41132434372047/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (142836092622171/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-295611141897527/6710000000000000 : ℚ), (-2788238846057959/8232500000000000 : ℚ), (-697548016052809/955000000000000 : ℚ)]
          pairSlope := ![(-109092908168049/209687500000000 : ℚ), (52146419011489/51453125000000 : ℚ), (4901516194021/2984375000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (73/164 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-109/1248 : ℚ), (237/352 : ℚ), (571/640 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1209777481529/10000000000000 : ℚ),(120977748153/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82659775823/312500000000 : ℚ),(2645112826337/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13844337051/10000000000000 : ℚ),(3461084263/2500000000000 : ℚ)⟩, ⟨(3436808571567/10000000000000 : ℚ),(214800535723/625000000000 : ℚ)⟩, ⟨(3674528048901/5000000000000 : ℚ),(7349056097803/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-3257441256123/16000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (55960288784301/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-289733662481223/6710000000000000 : ℚ), (-11153888784023787/32930000000000000 : ℚ), (-70758423230929/95500000000000 : ℚ)]
          pairSlope := ![(-106608516425541/209687500000000 : ℚ), (1032684480372919/1029062500000000 : ℚ), (4922687409159/2984375000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (73/164 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-109/1248 : ℚ), (237/352 : ℚ), (571/640 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232674375437/2000000000000 : ℚ),(581685938593/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(508729898039/2000000000000 : ℚ),(635912372549/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(12255548687/10000000000000 : ℚ),(765971793/625000000000 : ℚ)⟩, ⟨(3369501289901/10000000000000 : ℚ),(1684750644951/5000000000000 : ℚ)⟩, ⟨(3653628392699/5000000000000 : ℚ),(7307256785399/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-59325989309163/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (35976358999629/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4692830934441/383750000000000 : ℚ), (-1638367037930627/3730000000000000 : ℚ), (-140022221961907/170000000000000 : ℚ)]
          pairSlope := ![(-41699925331701/191875000000000 : ℚ), (550230278245351/466250000000000 : ℚ), (145659737829/83007812500 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (167/328 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(17/312 : ℚ), (63/88 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1744882038503/10000000000000 : ℚ),(218110254813/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3331144351817/10000000000000 : ℚ),(1665572175909/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1616125541869/10000000000000 : ℚ),(161612554187/1000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(774505809/2000000000000 : ℚ),(1936264523/5000000000000 : ℚ)⟩, ⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-23651175938247/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (70953653797741/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(35922157141107/3070000000000000 : ℚ), (-3291799292578819/7460000000000000 : ℚ), (-142316660198273/170000000000000 : ℚ)]
          pairSlope := ![(-20012886966891/95937500000000 : ℚ), (1094335855190193/932500000000000 : ℚ), (2344819319529/1328125000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (167/328 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(17/312 : ℚ), (63/88 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1689369709873/10000000000000 : ℚ),(844684854937/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(645033216343/2000000000000 : ℚ),(806291520429/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1562489924181/10000000000000 : ℚ),(781244962091/5000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(837046161/2500000000000 : ℚ),(669636929/2000000000000 : ℚ)⟩, ⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-25193356779459/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (104903707041621/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-73910720233841/2030000000000000 : ℚ), (-11004402908323091/35710000000000000 : ℚ), (-528405617258951/1225000000000000 : ℚ)]
          pairSlope := ![(-64456369394037/126875000000000 : ℚ), (2186512300934361/2231875000000000 : ℚ), (11547503863743/9570312500000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (61/152 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(-27/368 : ℚ), (56/81 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(740981081747/10000000000000 : ℚ),(185245270437/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1942661241511/10000000000000 : ℚ),(242832655189/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8647549423/10000000000000 : ℚ),(540471839/625000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-395426389359/3200000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (40727735032589/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-72391388910959/2030000000000000 : ℚ), (-10993741515700393/35710000000000000 : ℚ), (-1062284270390503/2450000000000000 : ℚ)]
          pairSlope := ![(-7872378263101/15859375000000 : ℚ), (865503044480079/892750000000000 : ℚ), (2874238480383/2392578125000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (61/152 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(-27/368 : ℚ), (56/81 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28244742097/400000000000 : ℚ),(353059276213/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1851260683299/10000000000000 : ℚ),(18512606833/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(758872561/1000000000000 : ℚ),(7588725611/10000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-41675331090067/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (144020222882001/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(104187875481567/4190000000000000 : ℚ), (-11004402908323091/35710000000000000 : ℚ), (-112854530028931/165000000000000 : ℚ)]
          pairSlope := ![(-1798220071671/8183593750000 : ℚ), (2186512300934361/2231875000000000 : ℚ), (4032603643193/2578125000000 : ℚ)]
          pairLower := ![(-343/736 : ℚ), (61/152 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(19/184 : ℚ), (56/81 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1225745032059/10000000000000 : ℚ),(61287251603/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2667041164481/10000000000000 : ℚ),(1333520582241/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(318173521049/2500000000000 : ℚ),(1272694084197/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5439595541/2500000000000 : ℚ),(4351676433/2000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-16506184627951/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (90300655621/128000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(49882036892263/2095000000000000 : ℚ), (-10993741515700393/35710000000000000 : ℚ), (-28578996110801/41250000000000 : ℚ)]
          pairSlope := ![(-27728831512001/130937500000000 : ℚ), (865503044480079/892750000000000 : ℚ), (2021860251989/1289062500000 : ℚ)]
          pairLower := ![(-343/736 : ℚ), (61/152 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(19/184 : ℚ), (56/81 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1179013187709/10000000000000 : ℚ),(117901318771/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2565359534687/10000000000000 : ℚ),(80167485459/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(306256171673/2500000000000 : ℚ),(1225024686693/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(3884663321/2000000000000 : ℚ),(9711658303/5000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 0 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-969544131607/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (13490938997019/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9275010798577/24296875000000 : ℚ), (-3037185476903/36250000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-33571885798577/24296875000000 : ℚ), (3169304406369/4531250000000 : ℚ), (14621944773029/33671875000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (1/8 : ℚ), (0 : ℚ)]
          pairUpper := ![(-137/448 : ℚ), (35/48 : ℚ), (431/704 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28516003869/10000000000000 : ℚ),(2851600387/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1951814091/78125000000 : ℚ),(249832203649/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(408032628977/10000000000000 : ℚ),(204016314489/5000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩, ⟨(2658535413277/10000000000000 : ℚ),(1329267706639/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-71633918529/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (4931092074139/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1871431194987/4859375000000 : ℚ), (-828370929211/10000000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-6730806194987/4859375000000 : ℚ), (107652305679/156250000000 : ℚ), (7133790877609/16835937500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (1/8 : ℚ), (0 : ℚ)]
          pairUpper := ![(-137/448 : ℚ), (35/48 : ℚ), (431/704 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2558354233/1000000000000 : ℚ),(25583542331/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28017568603/1250000000000 : ℚ),(8965621953/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(384562578589/10000000000000 : ℚ),(38456257859/1000000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩, ⟨(103764230947/400000000000 : ℚ),(648526443419/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-9297179102079/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (56001831767613/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(96123841452607/11395000000000000 : ℚ), (-3037185476903/36250000000000 : ℚ), (-33060331387701/173000000000000 : ℚ)]
          pairSlope := ![(-448112041646997/712187500000000 : ℚ), (3169304406369/4531250000000 : ℚ), (46446878414453/54062500000000 : ℚ)]
          pairLower := ![(-10/13 : ℚ), (1/8 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(3/224 : ℚ), (35/48 : ℚ), (261/352 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(273446444177/10000000000000 : ℚ),(136723222089/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1037070958659/10000000000000 : ℚ),(51853547933/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(43805409/5000000000000 : ℚ),(87610819/10000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩, ⟨(222963710287/500000000000 : ℚ),(4459274205741/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-3581405583557/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (21344419308443/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(94853347511523/11395000000000000 : ℚ), (-828370929211/10000000000000 : ℚ), (-328917606286011/1730000000000000 : ℚ)]
          pairSlope := ![(-13821045130711/22255859375000 : ℚ), (107652305679/156250000000 : ℚ), (45893195830493/54062500000000 : ℚ)]
          pairLower := ![(-10/13 : ℚ), (1/8 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(3/224 : ℚ), (35/48 : ℚ), (261/352 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127907342269/5000000000000 : ℚ),(255814684539/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121275109707/1250000000000 : ℚ),(970200877657/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70615721/10000000000000 : ℚ),(35307861/5000000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩, ⟨(4393079580983/10000000000000 : ℚ),(549134947623/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 1 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-3736595022997/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (86903991328581/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-935261657881/130000000000000 : ℚ), (-167709199414919/530000000000000 : ℚ), (-240015829959073/1000000000000000 : ℚ)]
            pairSlope := ![(-58561782441/126953125000 : ℚ), (14203211992917/13250000000000 : ℚ), (27801418898649/31250000000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (7/20 : ℚ), (31/96 : ℚ)]
            pairUpper := ![(-1/64 : ℚ), (19/24 : ℚ), (247/352 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274749634043/5000000000000 : ℚ),(549499268087/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1609333172751/10000000000000 : ℚ),(100583323297/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(236327493301/5000000000000 : ℚ),(472654986603/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩, ⟨(1921261972007/5000000000000 : ℚ),(768504788803/2000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-7290565426323/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (33553258438007/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-913830471529/130000000000000 : ℚ), (-167967463948647/530000000000000 : ℚ), (-239076289236197/1000000000000000 : ℚ)]
            pairSlope := ![(-457616559329/1015625000000 : ℚ), (14107931083473/13250000000000 : ℚ), (27459147256761/31250000000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (7/20 : ℚ), (31/96 : ℚ)]
            pairUpper := ![(-1/64 : ℚ), (19/24 : ℚ), (247/352 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520754673307/10000000000000 : ℚ),(130188668327/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(762574055409/5000000000000 : ℚ),(1525148110819/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(446682324169/10000000000000 : ℚ),(44668232417/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩, ⟨(3775063809837/10000000000000 : ℚ),(1887531904919/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-8351212509417/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (52343221161519/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2810466768923/1390000000000000 : ℚ), (-36389408086757/152500000000000 : ℚ), (-155145038248353/1510000000000000 : ℚ)]
            pairSlope := ![(-3935531433463/8687500000000 : ℚ), (70497308277/74462890625 : ℚ), (14299316605453/23593750000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (37/128 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-1/224 : ℚ), (49/64 : ℚ), (217/352 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122811948667/5000000000000 : ℚ),(49124779467/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484659455199/5000000000000 : ℚ),(969318910399/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4511597/10000000000000 : ℚ),(2255799/5000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(1354397346789/5000000000000 : ℚ),(2708794693579/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-3210619583441/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (19910380644627/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2745325363927/1390000000000000 : ℚ), (-145238002197971/610000000000000 : ℚ), (-76385267042897/755000000000000 : ℚ)]
            pairSlope := ![(-384412533379/868750000000 : ℚ), (893684187921/953125000000 : ℚ), (27982792538393/47187500000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (37/128 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-1/224 : ℚ), (49/64 : ℚ), (217/352 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57332492561/2500000000000 : ℚ),(45865994049/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226254325507/2500000000000 : ℚ),(905017302029/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(430257/1250000000000 : ℚ),(3442057/10000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(1322031940363/5000000000000 : ℚ),(2644063880727/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/8 : ℚ)
        (.split 1 (3/8 : ℚ)
          (.cell
            { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-50571021379629/200000000000000 : ℚ)]
              slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (162677181373821/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(44877115569651/1130000000000000 : ℚ), (-2285522525533561/4450000000000000 : ℚ), (-42745504582346139/85570000000000000 : ℚ)]
              pairSlope := ![(-3745139127701/35312500000000 : ℚ), (734803463099787/556250000000000 : ℚ), (21885543082029/16712890625000 : ℚ)]
              pairLower := ![(-291/736 : ℚ), (69/134 : ℚ), (1273/2560 : ℚ)]
              pairUpper := ![(7/32 : ℚ), (19/24 : ℚ), (141/176 : ℚ)]
              anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185922872719/1250000000000 : ℚ),(1487382981753/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3012540395811/10000000000000 : ℚ),(753135098953/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(163294278127/2000000000000 : ℚ),(204117847659/2500000000000 : ℚ)⟩, ⟨(833066352587/5000000000000 : ℚ),(66645308207/400000000000 : ℚ)⟩, ⟨(758156369317/5000000000000 : ℚ),(303262547727/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩, ⟨(686937798739/1250000000000 : ℚ),(5495502389913/10000000000000 : ℚ)⟩] }
            { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-20101355311097/80000000000000 : ℚ)]
              slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (63977911147007/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(10627027925971/282500000000000 : ℚ), (-2303583984248493/4450000000000000 : ℚ), (-8614280570861319/17114000000000000 : ℚ)]
              pairSlope := ![(-3601787497407/35312500000000 : ℚ), (733312885479531/556250000000000 : ℚ), (21838600105839/16712890625000 : ℚ)]
              pairLower := ![(-291/736 : ℚ), (69/134 : ℚ), (1273/2560 : ℚ)]
              pairUpper := ![(7/32 : ℚ), (19/24 : ℚ), (141/176 : ℚ)]
              anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89738193353/625000000000 : ℚ),(1435811093649/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1454043435159/5000000000000 : ℚ),(2908086870319/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(77945622583/1000000000000 : ℚ),(779456225831/10000000000000 : ℚ)⟩, ⟨(805873376617/5000000000000 : ℚ),(322349350647/2000000000000 : ℚ)⟩, ⟨(732130011403/5000000000000 : ℚ),(1464260022807/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩, ⟨(339682161719/625000000000 : ℚ),(1086982917501/2000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-6805677860959/40000000000000 : ℚ)]
              slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (25352591062023/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(58622759352351/1455800000000000 : ℚ), (-124513289225681/295000000000000 : ℚ), (-412474228615081/1245000000000000 : ℚ)]
              pairSlope := ![(-177394953514807/2274687500000000 : ℚ), (5468402293467/4609375000000 : ℚ), (20434301682817/19453125000000 : ℚ)]
              pairLower := ![(-631/1696 : ℚ), (11/24 : ℚ), (25/64 : ℚ)]
              pairUpper := ![(27/112 : ℚ), (49/64 : ℚ), (131/176 : ℚ)]
              anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000834979551/10000000000000 : ℚ),(31276093111/312500000000 : ℚ)⟩]
              anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(586865533843/2500000000000 : ℚ),(2347462135373/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(34641723017/500000000000 : ℚ),(692834460341/10000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
              upperPowers := ![⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(901110999201/2000000000000 : ℚ),(2252777498003/5000000000000 : ℚ)⟩] }
            { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-2685398246767/16000000000000 : ℚ)]
              slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (49489090285437/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(346298321788187/9098750000000000 : ℚ), (-250193497793401/590000000000000 : ℚ), (-275267006157629/830000000000000 : ℚ)]
              pairSlope := ![(-170465506771161/2274687500000000 : ℚ), (5441480613669/4609375000000 : ℚ), (13513780124559/12968750000000 : ℚ)]
              pairLower := ![(-631/1696 : ℚ), (11/24 : ℚ), (25/64 : ℚ)]
              pairUpper := ![(27/112 : ℚ), (49/64 : ℚ), (131/176 : ℚ)]
              anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191814160483/2000000000000 : ℚ),(59941925151/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2249504103883/10000000000000 : ℚ),(562376025971/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(164854066629/2500000000000 : ℚ),(659416266517/10000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(1109880536017/2500000000000 : ℚ),(4439522144069/10000000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-23546167460169/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (100531289252799/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(10249031766303/290000000000000 : ℚ), (-2212715732341/11503906250000 : ℚ), (-95121752196863/260000000000000 : ℚ)]
            pairSlope := ![(-1490779168653/9062500000000 : ℚ), (9049662606783/11503906250000 : ℚ), (4626706601879/4062500000000 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (37/128 : ℚ), (25/64 : ℚ)]
            pairUpper := ![(1/6 : ℚ), (49/74 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346267168531/5000000000000 : ℚ),(692534337063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(930845270859/5000000000000 : ℚ),(1861690541719/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-9227754631183/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (38981348976691/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(609925665717/18125000000000 : ℚ), (-3373103780381363/17670000000000000 : ℚ), (-95443367644713/260000000000000 : ℚ)]
            pairSlope := ![(-574315476561/3625000000000 : ℚ), (106896177815633/138046875000000 : ℚ), (4601838282109/4062500000000 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (37/128 : ℚ), (25/64 : ℚ)]
            pairUpper := ![(1/6 : ℚ), (49/74 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659125330797/10000000000000 : ℚ),(329562665399/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88593974947/500000000000 : ℚ),(1771879498941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-5/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 0 (3/8 : ℚ)
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-5666441341633/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (41002106878053/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-815137904423/2125000000000 : ℚ), (-2411890613059907/51190000000000000 : ℚ), (-19649738451719/38000000000000 : ℚ)]
            pairSlope := ![(-2940137904423/2125000000000 : ℚ), (1240464288120277/3199375000000000 : ℚ), (8187497622201/5937500000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (11/83 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(-113/368 : ℚ), (85/176 : ℚ), (83/96 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83330019729/5000000000000 : ℚ),(166660039459/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(759298275519/10000000000000 : ℚ),(2372807111/31250000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21341227961/5000000000000 : ℚ),(42682455923/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(103148447481/2500000000000 : ℚ),(16503751597/400000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(6751161857313/10000000000000 : ℚ),(3375580928657/5000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-2162870261563/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (15484815947227/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20559782290259/53125000000000 : ℚ), (-2343875445596819/51190000000000000 : ℚ), (-198284258175079/380000000000000 : ℚ)]
            pairSlope := ![(-73684782290259/53125000000000 : ℚ), (599242972611503/1599687500000000 : ℚ), (16372363587903/11875000000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (11/83 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(-113/368 : ℚ), (85/176 : ℚ), (83/96 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(154490732967/10000000000000 : ℚ),(19311341621/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87981908791/1250000000000 : ℚ),(703855270329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19290129113/5000000000000 : ℚ),(38580258227/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(972353601/25000000000 : ℚ),(388941440401/10000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(6702222835707/10000000000000 : ℚ),(1675555708927/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-368119801883/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (4039761960099/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1131584643241/3750000000000 : ℚ), (-87532779628409/3925000000000000 : ℚ), (-21568911591109/77500000000000 : ℚ)]
            pairSlope := ![(-4881584643241/3750000000000 : ℚ), (297015137845283/981250000000000 : ℚ), (4984325509007/4843750000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (1/13 : ℚ), (5/16 : ℚ)]
            pairUpper := ![(-1/4 : ℚ), (73/164 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54135264981/10000000000000 : ℚ),(27067632491/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187026016671/5000000000000 : ℚ),(374052033343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-688074898837/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (7471058087757/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2279029130879/7500000000000 : ℚ), (-1055465876419/49062500000000 : ℚ), (-8629917937887/31000000000000 : ℚ)]
            pairSlope := ![(-9779029130879/7500000000000 : ℚ), (114178453230413/392500000000000 : ℚ), (4947617338521/4843750000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (1/13 : ℚ), (5/16 : ℚ)]
            pairUpper := ![(-1/4 : ℚ), (73/164 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24574103529/5000000000000 : ℚ),(49148207059/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(339593549443/10000000000000 : ℚ),(84898387361/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-387762339827/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (7576146345087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-39602943756333/84218750000000 : ℚ), (95364760880233/14150000000000000 : ℚ), (-843394652103961/1877500000000000 : ℚ)]
            pairSlope := ![(-123821693756333/84218750000000 : ℚ), (60083736441729/442187500000000 : ℚ), (18848218714829/14667968750000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/21 : ℚ), (3/7 : ℚ)]
            pairUpper := ![(-309/848 : ℚ), (59/176 : ℚ), (217/256 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11404774699/10000000000000 : ℚ),(114047747/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14029900639/1000000000000 : ℚ),(140299006391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(269158379/1000000000000 : ℚ),(2691583791/10000000000000 : ℚ)⟩, ⟨(1014992141347/10000000000000 : ℚ),(253748035337/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(130993301791/2000000000000 : ℚ),(163741627239/2500000000000 : ℚ)⟩, ⟨(130724273527/2500000000000 : ℚ),(522897094109/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-140836865817/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (544513783319/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4003012620647/8421875000000 : ℚ), (44999808087961/7075000000000000 : ℚ), (-849269577868317/1877500000000000 : ℚ)]
            pairSlope := ![(-12424887620647/8421875000000 : ℚ), (56915788628391/442187500000000 : ℚ), (37622437629679/29335937500000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/21 : ℚ), (3/7 : ℚ)]
            pairUpper := ![(-309/848 : ℚ), (59/176 : ℚ), (217/256 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78592001/78125000000 : ℚ),(10059776129/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30938283143/2500000000000 : ℚ),(123753132573/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2311516189/10000000000000 : ℚ),(231151619/1000000000000 : ℚ)⟩, ⟨(972890226227/10000000000000 : ℚ),(243222556557/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(622726324039/10000000000000 : ℚ),(15568158101/250000000000 : ℚ)⟩, ⟨(495088906911/10000000000000 : ℚ),(15471528341/312500000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-8935328649/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (705436794657/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9857080085453/24765625000000 : ℚ), (1426869113039/131200000000000 : ℚ), (-4357006829913487/17865000000000000 : ℚ)]
            pairSlope := ![(-34622705085453/24765625000000 : ℚ), (1165090697311/13120000000000 : ℚ), (33932022335491/34892578125000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/10 : ℚ), (2/7 : ℚ)]
            pairUpper := ![(-147/464 : ℚ), (49/166 : ℚ), (803/1024 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131401891/5000000000000 : ℚ),(262803783/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2612728869/2000000000000 : ℚ),(6531822173/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(339638004249/10000000000000 : ℚ),(1358552017/40000000000 : ℚ)⟩]
            upperPowers := ![⟨(448908941943/10000000000000 : ℚ),(56113617743/1250000000000 : ℚ)⟩, ⟨(185441778037/5000000000000 : ℚ),(14835342243/400000000000 : ℚ)⟩, ⟨(2593534883231/5000000000000 : ℚ),(5187069766463/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-3026481427/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (236409754691/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-79583745195499/198125000000000 : ℚ), (162527898179/16000000000000 : ℚ), (-8701576844159779/35730000000000000 : ℚ)]
            pairSlope := ![(-277708745195499/198125000000000 : ℚ), (670377138087/8000000000000 : ℚ), (1345506927107/1395703125000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/10 : ℚ), (2/7 : ℚ)]
            pairUpper := ![(-147/464 : ℚ), (49/166 : ℚ), (803/1024 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216177243/10000000000000 : ℚ),(54044311/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537294897/500000000000 : ℚ),(10745897941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(52979546571/1250000000000 : ℚ),(423836372569/10000000000000 : ℚ)⟩, ⟨(348932946649/10000000000000 : ℚ),(6978658933/200000000000 : ℚ)⟩, ⟨(5124398185701/10000000000000 : ℚ),(2562199092851/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-380261946661/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (-7483544715789/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3142202642017/6035156250000 : ℚ), (44124751458497/1066250000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-9177358892017/6035156250000 : ℚ), (23176379009583/213250000000000 : ℚ), (1223769951891/2968750000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-2/9 : ℚ), (0 : ℚ)]
          pairUpper := ![(-203/512 : ℚ), (61/152 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111841749/100000000000 : ℚ),(11184174901/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138584161403/10000000000000 : ℚ),(34646040351/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172316241271/10000000000000 : ℚ),(21539530159/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-138062744831/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (-2688318969787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-105979600709/201171875000 : ℚ), (83653462122011/2132500000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-307151475709/201171875000 : ℚ), (13941321377661/133281250000000 : ℚ), (29807117203/74218750000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-2/9 : ℚ), (0 : ℚ)]
          pairUpper := ![(-203/512 : ℚ), (61/152 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9861624629/10000000000000 : ℚ),(986162463/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15274539601/1250000000000 : ℚ),(122196316809/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159832682043/10000000000000 : ℚ),(39958170511/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-63705285097/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (2429814205521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-254316460231499/1730000000000000 : ℚ), (44124751458497/1066250000000000 : ℚ), (-21428577371779/115000000000000 : ℚ)]
          pairSlope := ![(-3119971956503/3378906250000 : ℚ), (23176379009583/213250000000000 : ℚ), (6038032644309/7187500000000 : ℚ)]
          pairLower := ![(-27/32 : ℚ), (-2/9 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(-43/256 : ℚ), (61/152 : ℚ), (35/48 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(936842427/5000000000000 : ℚ),(374736971/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44996559361/10000000000000 : ℚ),(22498279681/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩, ⟨(172316241271/10000000000000 : ℚ),(21539530159/1250000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-22376926961/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (844457602131/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-253509111398339/1730000000000000 : ℚ), (83653462122011/2132500000000000 : ℚ), (-42610859610473/230000000000000 : ℚ)]
          pairSlope := ![(-6193382195313/6757812500000 : ℚ), (13941321377661/133281250000000 : ℚ), (46575380469/56152343750 : ℚ)]
          pairLower := ![(-27/32 : ℚ), (-2/9 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(-43/256 : ℚ), (61/152 : ℚ), (35/48 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(399587981/2500000000000 : ℚ),(63934077/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1919221823/500000000000 : ℚ),(38384436461/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩, ⟨(159832682043/10000000000000 : ℚ),(39958170511/2500000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (1/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-3711831711673/40000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (86540920084557/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2544796617403/30000000000000 : ℚ), (-10671741580307249/72290000000000000 : ℚ), (-1622516399802311/2395000000000000 : ℚ)]
            pairSlope := ![(-2744522948833/4687500000000 : ℚ), (1413631735963513/2259062500000000 : ℚ), (3682914750897/2338867187500 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (49/166 : ℚ), (291/512 : ℚ)]
            pairUpper := ![(-5/32 : ℚ), (191/352 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34116100291/625000000000 : ℚ),(545857604657/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(320521926239/2000000000000 : ℚ),(400652407799/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(185441778037/5000000000000 : ℚ),(14835342243/400000000000 : ℚ)⟩, ⟨(2175114760833/10000000000000 : ℚ),(1087557380417/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(76768824651/400000000000 : ℚ),(479805154069/2500000000000 : ℚ)⟩, ⟨(7085667762029/10000000000000 : ℚ),(708566776203/1000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-7241357380373/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (33408964116693/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2503109885947/30000000000000 : ℚ), (-5260719546302207/36145000000000000 : ℚ), (-410951021669503/598750000000000 : ℚ)]
            pairSlope := ![(-2685132910417/4687500000000 : ℚ), (1380920478580093/2259062500000000 : ℚ), (3694559124669/2338867187500 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (49/166 : ℚ), (291/512 : ℚ)]
            pairUpper := ![(-5/32 : ℚ), (191/352 : ℚ), (169/192 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(258619906441/5000000000000 : ℚ),(517239812883/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1518589278031/10000000000000 : ℚ),(94911829877/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(348932946649/10000000000000 : ℚ),(6978658933/200000000000 : ℚ)⟩, ⟨(2114527448347/10000000000000 : ℚ),(528631862087/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(186144168551/1000000000000 : ℚ),(1861441685511/10000000000000 : ℚ)⟩, ⟨(7040606281239/10000000000000 : ℚ),(176015157031/250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-6592323112009/40000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (124246095610059/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-357494556403/265000000000000 : ℚ), (-7694968186391/32980000000000 : ℚ), (-6600568358438049/8530000000000000 : ℚ)]
            pairSlope := ![(-8227051778453/33125000000000 : ℚ), (834527568931991/1030625000000000 : ℚ), (3526176906993/2082519531250 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (125/332 : ℚ), (633/1024 : ℚ)]
            pairUpper := ![(-1/184 : ℚ), (53/88 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121182410147/1250000000000 : ℚ),(969459281177/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(287606702801/1250000000000 : ℚ),(2300853622409/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(715458106999/10000000000000 : ℚ),(715458107/10000000000 : ℚ)⟩, ⟨(1364426477179/5000000000000 : ℚ),(2728852954359/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7673471/10000000000000 : ℚ),(59949/78125000000 : ℚ)⟩, ⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-519935688917/3200000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (48477889027579/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-34305804873/26500000000000 : ℚ), (-477800453493987/2061250000000000 : ℚ), (-6701630454152521/8530000000000000 : ℚ)]
            pairSlope := ![(-7893938622537/33125000000000 : ℚ), (410514378120451/515312500000000 : ℚ), (7088489902467/4165039062500 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (125/332 : ℚ), (633/1024 : ℚ)]
            pairUpper := ![(-1/184 : ℚ), (53/88 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18569131747/200000000000 : ℚ),(928456587351/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(275442551293/1250000000000 : ℚ),(440708082069/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(136270798659/2000000000000 : ℚ),(42584624581/625000000000 : ℚ)⟩, ⟨(333000844427/1250000000000 : ℚ),(2664006755417/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(236489/400000000000 : ℚ),(2956113/5000000000000 : ℚ)⟩, ⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-348346939337/200000000000000 : ℚ), (-17/10 : ℚ), (-127236796799/1600000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-7081688365533/200000000000000 : ℚ), (27/10 : ℚ), (78526084812957/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5671339067501/345000000000000 : ℚ), (-68970643150611/530000000000000 : ℚ), (-95367744183557/206000000000000 : ℚ)]
          pairSlope := ![(-36524622191473/86250000000000 : ℚ), (16304534193413/26500000000000 : ℚ), (5221707757747/4023437500000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/4 : ℚ), (113/256 : ℚ)]
          pairUpper := ![(1/26 : ℚ), (47/82 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(467782341171/10000000000000 : ℚ),(116945585293/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(290837351159/2000000000000 : ℚ),(363546688949/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1512070221/10000000000000 : ℚ),(756035111/5000000000000 : ℚ)⟩, ⟨(1112594270991/5000000000000 : ℚ),(2225188541983/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-126270127561/80000000000000 : ℚ), (-7/4 : ℚ), (-6187896496037/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-2539833422621/80000000000000 : ℚ), (11/4 : ℚ), (30228322547973/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1844456442503/115000000000000 : ℚ), (-67957592235841/530000000000000 : ℚ), (-480309013799809/1030000000000000 : ℚ)]
          pairSlope := ![(-11892930781771/28750000000000 : ℚ), (39834524149627/66250000000000 : ℚ), (1303069390887/1005859375000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/4 : ℚ), (113/256 : ℚ)]
          pairUpper := ![(1/26 : ℚ), (47/82 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220996303429/5000000000000 : ℚ),(441992606859/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1374014661271/10000000000000 : ℚ),(171751832659/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(256952761/2000000000000 : ℚ),(642381903/5000000000000 : ℚ)⟩, ⟨(1082059194307/5000000000000 : ℚ),(432823677723/2000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-4290631304029/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (34415470708047/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-55065566467097/610000000000000 : ℚ), (-76759445178159/2690000000000000 : ℚ), (-90010504370611/199625000000000 : ℚ)]
          pairSlope := ![(-2831782105229/4765625000000 : ℚ), (977426356049/3362500000000 : ℚ), (40641941989803/31191406250000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (17/160 : ℚ), (47/112 : ℚ)]
          pairUpper := ![(-153/928 : ℚ), (145/352 : ℚ), (443/512 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7887189897/625000000000 : ℚ),(126195038353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63732353163/1000000000000 : ℚ),(637323531631/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(23501096973/10000000000000 : ℚ),(11750548487/5000000000000 : ℚ)⟩, ⟨(958904938287/10000000000000 : ℚ),(59931558643/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(38481973107/5000000000000 : ℚ),(15392789243/2000000000000 : ℚ)⟩, ⟨(912070511563/10000000000000 : ℚ),(228017627891/2500000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-1629312659559/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (12930542652159/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-379316744851691/4270000000000000 : ℚ), (-36981899546437/1345000000000000 : ℚ), (-7253808806129111/15970000000000000 : ℚ)]
          pairSlope := ![(-77588822070799/133437500000000 : ℚ), (4683247628719/16812500000000 : ℚ), (8117127677127/6238281250000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (17/160 : ℚ), (47/112 : ℚ)]
          pairUpper := ![(-153/928 : ℚ), (145/352 : ℚ), (443/512 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116379475681/10000000000000 : ℚ),(58189737841/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293875969367/5000000000000 : ℚ),(117550387747/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(525224033/250000000000 : ℚ),(21008961321/10000000000000 : ℚ)⟩, ⟨(229540622799/2500000000000 : ℚ),(918162491197/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2813225151/400000000000 : ℚ),(8791328597/1250000000000 : ℚ)⟩, ⟨(436254265089/5000000000000 : ℚ),(872508530179/10000000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-2545844406663/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (68252036439069/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1605607752131/492500000000000 : ℚ), (-406784073333353/4915000000000000 : ℚ), (-495710513349199/887500000000000 : ℚ)]
          pairSlope := ![(-31117629085487/123125000000000 : ℚ), (893466852883/1919921875000 : ℚ), (39985824806277/27734375000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (67/320 : ℚ), (109/224 : ℚ)]
          pairUpper := ![(-3/232 : ℚ), (43/88 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(374388883331/10000000000000 : ℚ),(93597220833/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1263926600723/10000000000000 : ℚ),(315981650181/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(1430151002719/10000000000000 : ℚ),(8938443767/62500000000 : ℚ)⟩]
          upperPowers := ![⟨(79691101/10000000000000 : ℚ),(39845551/5000000000000 : ℚ)⟩, ⟨(1446310753537/10000000000000 : ℚ),(723155376769/5000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-4932090478137/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (26165231978259/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-770610522849/246250000000000 : ℚ), (-397527157573433/4915000000000000 : ℚ), (-100175596035873/177500000000000 : ℚ)]
          pairSlope := ![(-29857992859749/123125000000000 : ℚ), (13857256416773/30718750000000 : ℚ), (8005867808939/5546875000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (67/320 : ℚ), (109/224 : ℚ)]
          pairUpper := ![(-3/232 : ℚ), (43/88 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22018261063/625000000000 : ℚ),(352292177009/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297332181571/2500000000000 : ℚ),(237865745257/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(1379560715679/10000000000000 : ℚ),(8622254473/62500000000 : ℚ)⟩]
          upperPowers := ![⟨(64119701/10000000000000 : ℚ),(32059851/5000000000000 : ℚ)⟩, ⟨(1395439153817/10000000000000 : ℚ),(697719576909/5000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-3393104431671/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (29687892038271/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-51983597286137/1410000000000000 : ℚ), (-153365978336431/2582500000000000 : ℚ), (-1942040717913/16000000000000 : ℚ)]
          pairSlope := ![(-560435588311/1101562500000 : ℚ), (594374509532003/1291250000000000 : ℚ), (3527185055543/5000000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (19/136 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-19/256 : ℚ), (41/76 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19959437833/2000000000000 : ℚ),(49898594583/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274887889243/5000000000000 : ℚ),(549775778487/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-1282900517707/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (2221185931217/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-50917102885913/1410000000000000 : ℚ), (-599167777705147/10330000000000000 : ℚ), (-9603940649699/80000000000000 : ℚ)]
          pairSlope := ![(-136898726689/275390625000 : ℚ), (577320148563/1291250000000 : ℚ), (3468443283137/5000000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (19/136 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-19/256 : ℚ), (41/76 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91635751263/10000000000000 : ℚ),(2863617227/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(504814984367/10000000000000 : ℚ),(31550936523/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-11355666165179/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (63517406337513/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(264919623156089/10625000000000000 : ℚ), (-153365978336431/2582500000000000 : ℚ), (-139512891067863/385000000000000 : ℚ)]
          pairSlope := ![(-18677975294603/83007812500000 : ℚ), (594374509532003/1291250000000000 : ℚ), (54379726923/48125000000 : ℚ)]
          pairLower := ![(-437/928 : ℚ), (19/136 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (41/76 : ℚ), (19/24 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333990181327/10000000000000 : ℚ),(20874386333/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1176248265509/10000000000000 : ℚ),(117624826551/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1308941821873/10000000000000 : ℚ),(654470910937/5000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-4390595929493/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (24298720864297/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(126918313830849/5312500000000000 : ℚ), (-599167777705147/10330000000000000 : ℚ), (-139952732015113/385000000000000 : ℚ)]
          pairSlope := ![(-36018369998617/166015625000000 : ℚ), (577320148563/1291250000000 : ℚ), (1689796432539/1503906250000 : ℚ)]
          pairLower := ![(-437/928 : ℚ), (19/136 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (41/76 : ℚ), (19/24 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156806997481/5000000000000 : ℚ),(313613994963/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1104487312013/10000000000000 : ℚ),(552243656007/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(252114028923/2000000000000 : ℚ),(157571268077/1250000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-759227901491/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (11565872335377/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-37521334261517/710000000000000 : ℚ), (-159141672539/97375000000000 : ℚ), (-59608947600093/502000000000000 : ℚ)]
          pairSlope := ![(-23710932013917/44375000000000 : ℚ), (57343142142819/243437500000000 : ℚ), (3389410351363/4902343750000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/144 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-7/68 : ℚ), (11/26 : ℚ), (347/512 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4466046479/2000000000000 : ℚ),(5582558099/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8567312841/400000000000 : ℚ),(107091410513/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(14873777/10000000000000 : ℚ),(7436889/5000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(539424481/250000000000 : ℚ),(21576979241/10000000000000 : ℚ)⟩, ⟨(980239525791/10000000000000 : ℚ),(30632485181/312500000000 : ℚ)⟩, ⟨(699665859699/2000000000000 : ℚ),(54661395289/156250000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-279207261491/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (4208358659153/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-36804337913873/710000000000000 : ℚ), (-12197462892479/7790000000000000 : ℚ), (-73652598207527/627500000000000 : ℚ)]
          pairSlope := ![(-23175665279927/44375000000000 : ℚ), (27464625523647/121718750000000 : ℚ), (1665385307141/2451171875000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/144 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-7/68 : ℚ), (11/26 : ℚ), (347/512 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19943375819/10000000000000 : ℚ),(997168791/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191289029961/10000000000000 : ℚ),(95644514981/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(4814598861/2500000000000 : ℚ),(3851679089/2000000000000 : ℚ)⟩, ⟨(93897315757/1000000000000 : ℚ),(938973157571/10000000000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-4168334295231/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (33794530113663/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(39615411777157/3146000000000000 : ℚ), (-159141672539/97375000000000 : ℚ), (-90404302042197/252500000000000 : ℚ)]
          pairSlope := ![(-25849577885051/92167968750000 : ℚ), (57343142142819/243437500000000 : ℚ), (4414301773173/3945312500000 : ℚ)]
          pairLower := ![(-255/512 : ℚ), (1/144 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(3/68 : ℚ), (11/26 : ℚ), (201/256 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24519613501/2000000000000 : ℚ),(61299033753/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312912315867/5000000000000 : ℚ),(125164926347/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1522753451439/10000000000000 : ℚ),(19034418143/125000000000 : ℚ)⟩, ⟨(14873777/10000000000000 : ℚ),(7436889/5000000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(547511609/2500000000000 : ℚ),(2190046437/10000000000000 : ℚ)⟩, ⟨(980239525791/10000000000000 : ℚ),(30632485181/312500000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-1582024514193/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (12690445896381/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(38188712806887/3146000000000000 : ℚ), (-12197462892479/7790000000000000 : ℚ), (-181326783648369/505000000000000 : ℚ)]
          pairSlope := ![(-24968264345003/92167968750000 : ℚ), (27464625523647/121718750000000 : ℚ), (2194010438447/1972656250000 : ℚ)]
          pairLower := ![(-255/512 : ℚ), (1/144 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(3/68 : ℚ), (11/26 : ℚ), (201/256 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28250437753/2500000000000 : ℚ),(113001751013/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115367689967/2000000000000 : ℚ),(144209612459/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1470595062529/10000000000000 : ℚ),(147059506253/1000000000000 : ℚ)⟩, ⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(187363047/1000000000000 : ℚ),(1873630471/10000000000000 : ℚ)⟩, ⟨(93897315757/1000000000000 : ℚ),(938973157571/10000000000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1/2,1/2,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1/2,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1/2,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart000
end

section
namespace HlawkaHalfFarEta12CoverPart001
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/4 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (3/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-118382828151/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (-3589341176403/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2579212667841/7050781250000 : ℚ), (-350231573529301/20050000000000000 : ℚ), (32178454924459/1007500000000000 : ℚ)]
          pairSlope := ![(-9629993917841/7050781250000 : ℚ), (39930409941009/78320312500000 : ℚ), (1897478294789/15742187500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (1/29 : ℚ), (-2/11 : ℚ)]
          pairUpper := ![(-151/512 : ℚ), (73/112 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(696369577/2000000000000 : ℚ),(1740923943/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16617320261/2500000000000 : ℚ),(13293856209/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562983167/5000000000000 : ℚ),(225193267/2000000000000 : ℚ)⟩, ⟨(20047062023/2000000000000 : ℚ),(25058827529/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(185003041079/5000000000000 : ℚ),(370006082159/10000000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-42062711989/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (-1261836549611/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2601126613649/7050781250000 : ℚ), (-343134456262261/20050000000000000 : ℚ), (60908785267943/2015000000000000 : ℚ)]
          pairSlope := ![(-9651907863649/7050781250000 : ℚ), (312694493137607/626562500000000 : ℚ), (1820225652883/15742187500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (1/29 : ℚ), (-2/11 : ℚ)]
          pairUpper := ![(-151/512 : ℚ), (73/112 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1502239713/5000000000000 : ℚ),(3004479427/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143390517/25000000000 : ℚ),(57356206801/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475746399/5000000000000 : ℚ),(951492799/10000000000000 : ℚ)⟩, ⟨(92045509049/10000000000000 : ℚ),(1840910181/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(6961842727/200000000000 : ℚ),(348092136351/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-5955490908839/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-42306849636057/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4939524127781/8476562500000 : ℚ), (12992263531841/519000000000000 : ℚ), (525472038788259/16070000000000000 : ℚ)]
            pairSlope := ![(-13416086627781/8476562500000 : ℚ), (12677358373771/40546875000000 : ℚ), (-5599008859499/62773437500000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/13 : ℚ), (-4/11 : ℚ)]
            pairUpper := ![(-167/384 : ℚ), (35/64 : ℚ), (53/256 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175161497317/10000000000000 : ℚ),(87580748659/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156692035689/2000000000000 : ℚ),(391730089223/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(211188449629/2000000000000 : ℚ),(527971124073/5000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-2275295305441/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-15992291380307/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-285949284989/484375000000 : ℚ), (31413837850043/1297500000000000 : ℚ), (495706690385387/16070000000000000 : ℚ)]
            pairSlope := ![(-770324284989/484375000000 : ℚ), (4922520061381/16218750000000 : ℚ), (-2682094363069/31386718750000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/13 : ℚ), (-4/11 : ℚ)]
            pairUpper := ![(-167/384 : ℚ), (35/64 : ℚ), (53/256 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40630273311/2500000000000 : ℚ),(32504218649/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181730583867/2500000000000 : ℚ),(726922335469/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(506441670897/5000000000000 : ℚ),(202576668359/2000000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-739046049537/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-11371331279439/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-65152848924133/252500000000000 : ℚ), (-8123469919007/790000000000000 : ℚ), (39734173715753/1478000000000000 : ℚ)]
            pairSlope := ![(-643977958689/631250000000 : ℚ), (2120832866503/4937500000000 : ℚ), (1630878301371/57734375000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (5/208 : ℚ), (-83/352 : ℚ)]
            pairUpper := ![(-55/192 : ℚ), (19/32 : ℚ), (37/128 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10868324257/5000000000000 : ℚ),(4347329703/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105290104439/5000000000000 : ℚ),(210580208879/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(53132227/1250000000000 : ℚ),(425057817/10000000000000 : ℚ)⟩, ⟨(101115017733/5000000000000 : ℚ),(202230035467/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(85507843323/2500000000000 : ℚ),(342031373293/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-271649787749/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-827101827013/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-260601786327063/1010000000000000 : ℚ), (-11879279616017/1185000000000000 : ℚ), (92966591742727/3695000000000000 : ℚ)]
            pairSlope := ![(-15984747594471/15781250000000 : ℚ), (15497407931603/37031250000000 : ℚ), (388483156259/14433593750000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (5/208 : ℚ), (-83/352 : ℚ)]
            pairUpper := ![(-55/192 : ℚ), (19/32 : ℚ), (37/128 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9701778133/5000000000000 : ℚ),(19403556267/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187977687957/10000000000000 : ℚ),(93988843979/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(188136226697/10000000000000 : ℚ),(94068113349/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(321306134371/10000000000000 : ℚ),(80326533593/2500000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-13580474194087/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-71091296987391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-22139015751041/30000000000000 : ℚ), (51174838032903/1490000000000000 : ℚ), (24506293461343/502000000000000 : ℚ)]
          pairSlope := ![(-52139015751041/30000000000000 : ℚ), (-565427245223/5820312500000 : ℚ), (-157575694629/19609375000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-3/8 : ℚ), (-1/3 : ℚ)]
          pairUpper := ![(-10/19 : ℚ), (53/256 : ℚ), (41/128 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(399425711589/10000000000000 : ℚ),(39942571159/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(658252749883/5000000000000 : ℚ),(1316505499767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(883761914391/5000000000000 : ℚ),(1767523828783/10000000000000 : ℚ)⟩, ⟨(28466032263/2000000000000 : ℚ),(35582540329/2500000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-5268229916863/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-5457277288837/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8434712998807/11250000000000 : ℚ), (12086237612431/372500000000000 : ℚ), (23174149682403/502000000000000 : ℚ)]
          pairSlope := ![(-19684712998807/11250000000000 : ℚ), (-542332917021/5820312500000 : ℚ), (-18970872981/2451171875000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-3/8 : ℚ), (-1/3 : ℚ)]
          pairUpper := ![(-10/19 : ℚ), (53/256 : ℚ), (41/128 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376302136917/10000000000000 : ℚ),(188151068459/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1240290292917/10000000000000 : ℚ),(620145146459/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(68467991599/400000000000 : ℚ),(213962473747/1250000000000 : ℚ)⟩, ⟨(65776194119/5000000000000 : ℚ),(131552388239/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-3083114250661/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-1118000430207/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-29543456996683/84375000000000 : ℚ), (9719219423909/342500000000000 : ℚ), (1061652470217/28750000000000 : ℚ)]
          pairSlope := ![(-5977618994551/5273437500000 : ℚ), (1235200689/53515625000 : ℚ), (242050270911/2246093750000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-63/256 : ℚ), (-5/24 : ℚ)]
          pairUpper := ![(-7/19 : ℚ), (37/128 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(906798309/100000000000 : ℚ),(90679830901/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(258796395881/5000000000000 : ℚ),(517592791763/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(226971630327/10000000000000 : ℚ),(28371453791/1250000000000 : ℚ)⟩, ⟨(28952005643/2000000000000 : ℚ),(18095003527/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-1163629871219/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-10437272550771/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2634490333147/7500000000000 : ℚ), (18205586389503/685000000000000 : ℚ), (8039169065491/230000000000000 : ℚ)]
          pairSlope := ![(-84574237939/75000000000 : ℚ), (7362343573/334472656250 : ℚ), (1860316620627/17968750000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-63/256 : ℚ), (-5/24 : ℚ)]
          pairUpper := ![(-7/19 : ℚ), (37/128 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83116419371/10000000000000 : ℚ),(20779104843/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23721073979/500000000000 : ℚ),(474421479581/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(42321066361/2000000000000 : ℚ),(105802665903/5000000000000 : ℚ)⟩, ⟨(33460051563/2500000000000 : ℚ),(133840206253/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 0 (1/4 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 0 (1/4 : ℚ)

private def cell0010LeftUpper : Fin 4 → ℚ := Function.update cell001LeftUpper 2 (-13/16 : ℚ)
private def cell0010RightLower : Fin 4 → ℚ := Function.update cell00RightLower 2 (-13/16 : ℚ)

private def cell00100Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (1/8 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-178145003890361/200000000000000 : ℚ), (-17/10 : ℚ), (-26875894042723/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-359462346194691/200000000000000 : ℚ), (27/10 : ℚ), (-109261931340357/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-431170467299/475097656250 : ℚ), (1249905760521/194000000000000 : ℚ), (-3745422231175469/133745000000000000 : ℚ)]
            pairSlope := ![(-906268123549/475097656250 : ℚ), (1511359595577/6062500000000 : ℚ), (-1066287790007/2612207031250 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/39 : ℚ), (-6/11 : ℚ)]
            pairUpper := ![(-1587/2560 : ℚ), (73/160 : ℚ), (-361/5120 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(104791178759/200000000000 : ℚ),(5239558937951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(790467471843/10000000000000 : ℚ),(197616867961/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1664177528679/2500000000000 : ℚ),(6656710114717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404673819779/2000000000000 : ℚ),(126460568681/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126492731/2500000000000 : ℚ),(20238837/400000000000 : ℚ)⟩, ⟨(1946471844637/10000000000000 : ℚ),(973235922319/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2749855011607/10000000000000 : ℚ),(343731876451/1250000000000 : ℚ)⟩, ⟨(1201843085357/10000000000000 : ℚ),(600921542679/5000000000000 : ℚ)⟩, ⟨(7766771897/10000000000000 : ℚ),(3883385949/5000000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-72481057300257/80000000000000 : ℚ), (-7/4 : ℚ), (-10558506299457/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-144705180685901/80000000000000 : ℚ), (11/4 : ℚ), (-42470584543849/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3514327843553/3800781250000 : ℚ), (7443821999731/1202800000000000 : ℚ), (-3644867156847763/133745000000000000 : ℚ)]
            pairSlope := ![(-7315109093553/3800781250000 : ℚ), (45052009442739/187937500000000 : ℚ), (-10348597818427/26122070312500 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/39 : ℚ), (-6/11 : ℚ)]
            pairUpper := ![(-1587/2560 : ℚ), (73/160 : ℚ), (-361/5120 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1294304594647/2500000000000 : ℚ),(5177218378589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188544755347/2500000000000 : ℚ),(754179021389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1315501642599/2000000000000 : ℚ),(1644377053249/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1930481115629/10000000000000 : ℚ),(193048111563/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105320361/2500000000000 : ℚ),(84256289/2000000000000 : ℚ)⟩, ⟨(377673097389/2000000000000 : ℚ),(944182743473/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1342445453223/5000000000000 : ℚ),(2684890906447/10000000000000 : ℚ)⟩, ⟨(231120202149/2000000000000 : ℚ),(577800505373/5000000000000 : ℚ)⟩, ⟨(6802247231/10000000000000 : ℚ),(106285113/156250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-178145003890361/200000000000000 : ℚ), (-17/10 : ℚ), (-59599633852103/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-359462346194691/200000000000000 : ℚ), (27/10 : ℚ), (-180403762939011/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19004227659067/21074218750000 : ℚ), (2450793830787/73000000000000 : ℚ), (-87765063212985539/583470000000000000 : ℚ)]
            pairSlope := ![(-40078446409067/21074218750000 : ℚ), (56400751727/1425781250000 : ℚ), (-44944055234573/56979492187500 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/4 : ℚ), (-8/11 : ℚ)]
            pairUpper := ![(-1737/2816 : ℚ), (41/128 : ℚ), (-2143/10240 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(104791178759/200000000000 : ℚ),(5239558937951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1752930407413/10000000000000 : ℚ),(876465203707/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1664177528679/2500000000000 : ℚ),(6656710114717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(835202606199/2500000000000 : ℚ),(3340810424797/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(542601948761/2000000000000 : ℚ),(1356504871903/5000000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(146537905199/10000000000000 : ℚ),(366344763/25000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-72481057300257/80000000000000 : ℚ), (-7/4 : ℚ), (-23762293317781/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-144705180685901/80000000000000 : ℚ), (11/4 : ℚ), (-71165606532031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19360381734289/21074218750000 : ℚ), (4607774406773/146000000000000 : ℚ), (-29030691725901359/194490000000000000 : ℚ)]
            pairSlope := ![(-40434600484289/21074218750000 : ℚ), (53968738969/1425781250000 : ℚ), (-7388314324303/9496582031250 : ℚ)]
            pairLower := ![(-1 : ℚ), (-1/4 : ℚ), (-8/11 : ℚ)]
            pairUpper := ![(-1737/2816 : ℚ), (41/128 : ℚ), (-2143/10240 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1294304594647/2500000000000 : ℚ),(5177218378589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(848653332777/5000000000000 : ℚ),(339461333111/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1315501642599/2000000000000 : ℚ),(1644377053249/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323480029691/1000000000000 : ℚ),(3234800296911/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2648254457401/10000000000000 : ℚ),(1324127228701/5000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(2710292013/200000000000 : ℚ),(135514600651/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-67291016087007/200000000000000 : ℚ), (-17/10 : ℚ), (-2730517644849/40000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-38946242678931/40000000000000 : ℚ), (27/10 : ℚ), (-14265750273453/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-86128082413479777/206510000000000000 : ℚ), (32681182750567/565000000000000 : ℚ), (3965778008473763/167210000000000000 : ℚ)]
          pairSlope := ![(-1968590653478603/1613359375000000 : ℚ), (1507831831/11035156250 : ℚ), (-3571391682573/13063281250000 : ℚ)]
          pairLower := ![(-121/148 : ℚ), (-1/4 : ℚ), (-45/88 : ℚ)]
          pairUpper := ![(-593/1408 : ℚ), (73/160 : ℚ), (211/2560 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1979147531969/10000000000000 : ℚ),(197914753197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100386678119/2500000000000 : ℚ),(401546712477/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1803066790691/5000000000000 : ℚ),(3606133581383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1320902803097/10000000000000 : ℚ),(660451401549/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(290257782227/500000000000 : ℚ),(5805155644541/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(817599423801/5000000000000 : ℚ),(1635198847603/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(968323572111/10000000000000 : ℚ),(60520223257/625000000000 : ℚ)⟩, ⟨(1201843085357/10000000000000 : ℚ),(600921542679/5000000000000 : ℚ)⟩, ⟨(11838991887/10000000000000 : ℚ),(739936993/625000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-26889208750219/80000000000000 : ℚ), (-7/4 : ℚ), (-5296724335361/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-76990352659451/80000000000000 : ℚ), (11/4 : ℚ), (-5476042359513/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1731939098018759/4130200000000000 : ℚ), (62354913875673/1130000000000000 : ℚ), (3820616592091557/167210000000000000 : ℚ)]
          pairSlope := ![(-1961591872930789/1613359375000000 : ℚ), (7477041133/56500000000 : ℚ), (-8639530611327/32658203125000 : ℚ)]
          pairLower := ![(-121/148 : ℚ), (-1/4 : ℚ), (-45/88 : ℚ)]
          pairUpper := ![(-593/1408 : ℚ), (73/160 : ℚ), (211/2560 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1920657767871/10000000000000 : ℚ),(30010277623/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94584363131/2500000000000 : ℚ),(15133498101/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(87489037113/250000000000 : ℚ),(3499561484521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1244555081707/10000000000000 : ℚ),(311138770427/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5746984833733/10000000000000 : ℚ),(2873492416867/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(395318440229/2500000000000 : ℚ),(1581273760917/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(463674391153/5000000000000 : ℚ),(927348782307/10000000000000 : ℚ)⟩, ⟨(231120202149/2000000000000 : ℚ),(577800505373/5000000000000 : ℚ)⟩, ⟨(5225006701/5000000000000 : ℚ),(10450013403/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-178145003890361/200000000000000 : ℚ), (-17/10 : ℚ), (-48216322922751/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-359462346194691/200000000000000 : ℚ), (27/10 : ℚ), (-157865960578329/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-37506605346587/39882812500000 : ℚ), (110047385318977/2815000000000000 : ℚ), (-103487784433133/3085000000000000 : ℚ)]
          pairSlope := ![(-77389417846587/39882812500000 : ℚ), (-7944502038369/70375000000000 : ℚ), (-5719409173311/9640625000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-2/5 : ℚ), (-7/10 : ℚ)]
          pairUpper := ![(-1795/2816 : ℚ), (39/184 : ℚ), (-11/192 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(104791178759/200000000000 : ℚ),(5239558937951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283625428957/2000000000000 : ℚ),(709063572393/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1664177528679/2500000000000 : ℚ),(6656710114717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2923443714413/10000000000000 : ℚ),(1461721857207/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1482299188791/5000000000000 : ℚ),(2964598377583/10000000000000 : ℚ)⟩, ⟨(151658346567/10000000000000 : ℚ),(18957293321/1250000000000 : ℚ)⟩, ⟨(4434523211/10000000000000 : ℚ),(1108630803/2500000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-72481057300257/80000000000000 : ℚ), (-7/4 : ℚ), (-19148476555849/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-144705180685901/80000000000000 : ℚ), (11/4 : ℚ), (-12406190193859/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19116324260183/19941406250000 : ℚ), (834289908549/22520000000000 : ℚ), (-203661485319311/6170000000000000 : ℚ)]
          pairSlope := ![(-39057730510183/19941406250000 : ℚ), (-7640810507707/70375000000000 : ℚ), (-2247633373731/3856250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-2/5 : ℚ), (-7/10 : ℚ)]
          pairUpper := ![(-1795/2816 : ℚ), (39/184 : ℚ), (-11/192 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1294304594647/2500000000000 : ℚ),(5177218378589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170968540677/1250000000000 : ℚ),(1367748325417/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1315501642599/2000000000000 : ℚ),(1644377053249/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1409794340211/5000000000000 : ℚ),(2819588680423/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2898594452693/10000000000000 : ℚ),(1449297226347/5000000000000 : ℚ)⟩, ⟨(140339089979/10000000000000 : ℚ),(7016954499/500000000000 : ℚ)⟩, ⟨(3843717891/10000000000000 : ℚ),(960929473/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-67291016087007/200000000000000 : ℚ), (-17/10 : ℚ), (-3935768145507/40000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-38946242678931/40000000000000 : ℚ), (27/10 : ℚ), (-17958499843491/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-24853578816877957/50795000000000000 : ℚ), (110047385318977/2815000000000000 : ℚ), (7622044645349/310000000000000 : ℚ)]
          pairSlope := ![(-131719172475627/99208984375000 : ℚ), (-7944502038369/70375000000000 : ℚ), (-118373778357/484375000000 : ℚ)]
          pairLower := ![(-16/19 : ℚ), (-2/5 : ℚ), (-39/80 : ℚ)]
          pairUpper := ![(-651/1408 : ℚ), (39/184 : ℚ), (3/32 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1979147531969/10000000000000 : ℚ),(197914753197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(578789433161/10000000000000 : ℚ),(289394716581/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1803066790691/5000000000000 : ℚ),(3606133581383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(831412029791/5000000000000 : ℚ),(1662824059583/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6287662621161/10000000000000 : ℚ),(3143831310581/5000000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(718623604721/5000000000000 : ℚ),(1437247209443/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1245780421137/10000000000000 : ℚ),(622890210569/5000000000000 : ℚ)⟩, ⟨(151658346567/10000000000000 : ℚ),(18957293321/1250000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-26889208750219/80000000000000 : ℚ), (-7/4 : ℚ), (-7686565708119/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-76990352659451/80000000000000 : ℚ), (11/4 : ℚ), (-34701855357719/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-50103639408367971/101590000000000000 : ℚ), (834289908549/22520000000000 : ℚ), (731982837137/31000000000000 : ℚ)]
          pairSlope := ![(-210472308499057/158734375000000 : ℚ), (-7640810507707/70375000000000 : ℚ), (-685821040441/2906250000000 : ℚ)]
          pairLower := ![(-16/19 : ℚ), (-2/5 : ℚ), (-39/80 : ℚ)]
          pairUpper := ![(-651/1408 : ℚ), (39/184 : ℚ), (3/32 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1920657767871/10000000000000 : ℚ),(30010277623/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(549040407721/10000000000000 : ℚ),(274520203861/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(87489037113/250000000000 : ℚ),(3499561484521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(788678530857/5000000000000 : ℚ),(315471412343/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(623386724901/1000000000000 : ℚ),(6233867249011/10000000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(1386532983041/10000000000000 : ℚ),(693266491521/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(239728911529/2000000000000 : ℚ),(599322278823/5000000000000 : ℚ)⟩, ⟨(140339089979/10000000000000 : ℚ),(7016954499/500000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0010LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00100Data) reserveBounds (by decide +kernel)

private def cell00101Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-3763437931409/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-31688730772047/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-106886430259429/426250000000000 : ℚ), (-17474241904323/689500000000000 : ℚ), (1320153481304549/40685000000000000 : ℚ)]
          pairSlope := ![(-5387874691621/5328125000000 : ℚ), (6385315252251/17237500000000 : ℚ), (-8272065713329/63570312500000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (11/156 : ℚ), (-141/352 : ℚ)]
          pairUpper := ![(-179/640 : ℚ), (41/80 : ℚ), (227/1280 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55344675461/5000000000000 : ℚ),(110689350923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58682834763/1000000000000 : ℚ),(586828347631/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(7768261459/10000000000000 : ℚ),(388413073/500000000000 : ℚ)⟩, ⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(160319835373/5000000000000 : ℚ),(320639670747/10000000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(46856829647/5000000000000 : ℚ),(18742731859/2000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-1425652284193/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-2375436903807/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-854828083596891/3410000000000000 : ℚ), (-339131380201993/13790000000000000 : ℚ), (78190439323547/2542812500000000 : ℚ)]
          pairSlope := ![(-1337176178841/1332031250000 : ℚ), (30890970334731/86187500000000 : ℚ), (-7941508526391/63570312500000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (11/156 : ℚ), (-141/352 : ℚ)]
          pairUpper := ![(-179/640 : ℚ), (41/80 : ℚ), (227/1280 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25458076503/2500000000000 : ℚ),(101832306013/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67484002949/1250000000000 : ℚ),(539872023593/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1700893993/2500000000000 : ℚ),(6803575973/10000000000000 : ℚ)⟩, ⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(75212654291/2500000000000 : ℚ),(60170123433/2000000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(8594956653/1000000000000 : ℚ),(85949566531/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/8 : ℚ)
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-90036734166521/200000000000000 : ℚ), (-17/10 : ℚ), (-24017250621127/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-233916146047251/200000000000000 : ℚ), (27/10 : ℚ), (-20358603784773/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-143264237993081/319375000000000 : ℚ), (7790144202777/335000000000000 : ℚ), (-1627660175285429/45165000000000000 : ℚ)]
            pairSlope := ![(-25044608880093/19960937500000 : ℚ), (747298971087/5234375000000 : ℚ), (-7815619868903/17642578125000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (-17/128 : ℚ), (-199/352 : ℚ)]
            pairUpper := ![(-633/1408 : ℚ), (25/64 : ℚ), (-431/5120 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(264813924019/1000000000000 : ℚ),(2648139240191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706389724149/10000000000000 : ℚ),(14127794483/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1082945120589/2500000000000 : ℚ),(4331780482357/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1885055905997/10000000000000 : ℚ),(942527952999/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1154949111441/10000000000000 : ℚ),(577474555721/5000000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(6266567747/5000000000000 : ℚ),(2506627099/2000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-36172836988467/80000000000000 : ℚ), (-7/4 : ℚ), (-9415825808463/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-92982847064789/80000000000000 : ℚ), (11/4 : ℚ), (-39485070933011/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2306679571728113/5110000000000000 : ℚ), (3689353623701/167500000000000 : ℚ), (-198471509111911/5645625000000000 : ℚ)]
            pairSlope := ![(-6242310512801/4990234375000 : ℚ), (715139010363/5234375000000 : ℚ), (-7599951685997/17642578125000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (-17/128 : ℚ), (-199/352 : ℚ)]
            pairUpper := ![(-633/1408 : ℚ), (25/64 : ℚ), (-431/5120 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(2583774070603/10000000000000 : ℚ),(645943517651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(672558986317/10000000000000 : ℚ),(336279493159/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(4226493048399/10000000000000 : ℚ),(10566232621/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3589551903/20000000000 : ℚ),(1794775951501/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(5548465707/50000000000 : ℚ),(1109693141401/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(5537198653/5000000000000 : ℚ),(11074397307/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-27969797671449/200000000000000 : ℚ), (-17/10 : ℚ), (-6286663275591/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-4481651498229/8000000000000 : ℚ), (27/10 : ℚ), (-43773234757137/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-36105218421411229/209695000000000000 : ℚ), (7790144202777/335000000000000 : ℚ), (143720966819379/12401000000000000 : ℚ)]
            pairSlope := ![(-2420873388115281/3276484375000000 : ℚ), (747298971087/5234375000000 : ℚ), (-7404264450979/48441406250000 : ℚ)]
            pairLower := ![(-6655/10368 : ℚ), (-17/128 : ℚ), (-1041/2816 : ℚ)]
            pairUpper := ![(-193/704 : ℚ), (25/64 : ℚ), (181/2560 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36980372209/2000000000000 : ℚ),(92450930523/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(2074838656587/10000000000000 : ℚ),(518709664147/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(162123091693/2000000000000 : ℚ),(405307729233/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1510404590211/5000000000000 : ℚ),(3020809180423/10000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(680939948279/10000000000000 : ℚ),(17023498707/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(303779564131/10000000000000 : ℚ),(75944891033/2500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(782499819/1000000000000 : ℚ),(7824998191/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-10996380202231/80000000000000 : ℚ), (-7/4 : ℚ), (-2404227930227/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-43583119844363/80000000000000 : ℚ), (11/4 : ℚ), (-16563186132251/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-71533100815326829/419390000000000000 : ℚ), (3689353623701/167500000000000 : ℚ), (680648241108437/62005000000000000 : ℚ)]
            pairSlope := ![(-2378823169240089/3276484375000000 : ℚ), (715139010363/5234375000000 : ℚ), (-1410273662677/9688281250000 : ℚ)]
            pairLower := ![(-6655/10368 : ℚ), (-17/128 : ℚ), (-1041/2816 : ℚ)]
            pairUpper := ![(-193/704 : ℚ), (25/64 : ℚ), (181/2560 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171730566443/10000000000000 : ℚ),(42932641611/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3869240043/19531250000 : ℚ),(1981050902017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18821802423/250000000000 : ℚ),(752872096921/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2954581308493/10000000000000 : ℚ),(1477290654247/5000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(647887673623/10000000000000 : ℚ),(80985959203/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(142373050857/5000000000000 : ℚ),(56949220343/2000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1713547647/2500000000000 : ℚ),(6854190589/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-90036734166521/200000000000000 : ℚ), (-17/10 : ℚ), (-18325903359719/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-233916146047251/200000000000000 : ℚ), (27/10 : ℚ), (-85854491801037/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11444779876627/24250000000000 : ℚ), (21001601634331/646562500000000 : ℚ), (48396872114541/2845000000000000 : ℚ)]
          pairSlope := ![(-9726125848219/7578125000000 : ℚ), (1776447280739/129312500000000 : ℚ), (-2845290186201/8890625000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-43/160 : ℚ), (-173/320 : ℚ)]
          pairUpper := ![(-659/1408 : ℚ), (27/92 : ℚ), (5/96 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(264813924019/1000000000000 : ℚ),(2648139240191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538997157637/10000000000000 : ℚ),(269498578819/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1082945120589/2500000000000 : ℚ),(4331780482357/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(317979599263/2000000000000 : ℚ),(397474499079/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(143949738817/5000000000000 : ℚ),(57579895527/2000000000000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(643774033861/5000000000000 : ℚ),(1287548067723/10000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(3428362077/10000000000000 : ℚ),(1714181039/5000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-36172836988467/80000000000000 : ℚ), (-7/4 : ℚ), (-7148672005871/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-92982847064789/80000000000000 : ℚ), (11/4 : ℚ), (-33136207680499/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-460993510787487/970000000000000 : ℚ), (315404528774083/10345000000000000 : ℚ), (1170899885761/71125000000000 : ℚ)]
          pairSlope := ![(-194038534239/151562500000 : ℚ), (1698175347963/129312500000000 : ℚ), (-5519351129859/17781250000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-43/160 : ℚ), (-173/320 : ℚ)]
          pairUpper := ![(-659/1408 : ℚ), (27/92 : ℚ), (5/96 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(2583774070603/10000000000000 : ℚ),(645943517651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510619428989/10000000000000 : ℚ),(51061942899/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(4226493048399/10000000000000 : ℚ),(10566232621/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376547814551/2500000000000 : ℚ),(301238251641/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(33699100869/1250000000000 : ℚ),(269592806953/10000000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(619794322639/5000000000000 : ℚ),(1239588645279/10000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(2957478669/10000000000000 : ℚ),(295747867/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-27969797671449/200000000000000 : ℚ), (-17/10 : ℚ), (-1078200789741/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-4481651498229/8000000000000 : ℚ), (27/10 : ℚ), (-7947133585137/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5126246149192943/23965000000000000 : ℚ), (21001601634331/646562500000000 : ℚ), (124934192992901/4570000000000000 : ℚ)]
          pairSlope := ![(-154460037251751/187226562500000 : ℚ), (1776447280739/129312500000000 : ℚ), (-469738963457/5355468750000 : ℚ)]
          pairLower := ![(-407/608 : ℚ), (-43/160 : ℚ), (-891/2560 : ℚ)]
          pairUpper := ![(-219/704 : ℚ), (27/92 : ℚ), (3/16 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79279469833/5000000000000 : ℚ),(158558939667/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(2074838656587/10000000000000 : ℚ),(518709664147/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(735845702327/10000000000000 : ℚ),(91980712791/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(676698535413/2000000000000 : ℚ),(1691746338533/5000000000000 : ℚ)⟩, ⟨(143949738817/5000000000000 : ℚ),(57579895527/2000000000000 : ℚ)⟩, ⟨(578657910589/10000000000000 : ℚ),(57865791059/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(427319715309/10000000000000 : ℚ),(42731971531/1000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-10996380202231/80000000000000 : ℚ), (-7/4 : ℚ), (-2055838369477/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-43583119844363/80000000000000 : ℚ), (11/4 : ℚ), (-14992692624811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5094887160785039/23965000000000000 : ℚ), (315404528774083/10345000000000000 : ℚ), (29394426913467/1142500000000000 : ℚ)]
          pairSlope := ![(-304427765846347/374453125000000 : ℚ), (1698175347963/129312500000000 : ℚ), (-448739685127/5355468750000 : ℚ)]
          pairLower := ![(-407/608 : ℚ), (-43/160 : ℚ), (-891/2560 : ℚ)]
          pairUpper := ![(-219/704 : ℚ), (27/92 : ℚ), (3/16 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73422798909/5000000000000 : ℚ),(146845597819/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3869240043/19531250000 : ℚ),(1981050902017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1703715071/25000000000 : ℚ),(681486028401/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3316269237901/10000000000000 : ℚ),(1658134618951/5000000000000 : ℚ)⟩, ⟨(33699100869/1250000000000 : ℚ),(269592806953/10000000000000 : ℚ)⟩, ⟨(54891333509/1000000000000 : ℚ),(548913335091/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(80616975147/2000000000000 : ℚ),(50385609467/1250000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0010RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00101Data) reserveBounds (by decide +kernel)

private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  covered_rational_split 2 cell00100Proof cell00101Proof

private def cell0011Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-178145003890361/200000000000000 : ℚ), (-17/10 : ℚ), (-60057471589813/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-359462346194691/200000000000000 : ℚ), (27/10 : ℚ), (-181275092906031/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4606060007519/4702148437500 : ℚ), (77597747300519/8670000000000000 : ℚ), (-50068962960033/4970000000000000 : ℚ)]
          pairSlope := ![(-9308208445019/4702148437500 : ℚ), (-50198994412567/135468750000000 : ℚ), (-10037911491687/19414062500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-4/7 : ℚ), (-2/3 : ℚ)]
          pairUpper := ![(-1853/2816 : ℚ), (5/208 : ℚ), (-5/256 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(104791178759/200000000000 : ℚ),(5239558937951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441599055807/2500000000000 : ℚ),(1766396223229/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1664177528679/2500000000000 : ℚ),(6656710114717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1678473082463/5000000000000 : ℚ),(3356946164927/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3230393858167/10000000000000 : ℚ),(403799232271/1250000000000 : ℚ)⟩, ⟨(53132227/1250000000000 : ℚ),(425057817/10000000000000 : ℚ)⟩, ⟨(48528973/2000000000000 : ℚ),(121322433/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-72481057300257/80000000000000 : ℚ), (-7/4 : ℚ), (-23948226152141/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-144705180685901/80000000000000 : ℚ), (11/4 : ℚ), (-71519463000491/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12528110161751/12539062500000 : ℚ), (37703106098003/4335000000000000 : ℚ), (-49083821425091/4970000000000000 : ℚ)]
          pairSlope := ![(-25067172661751/12539062500000 : ℚ), (-12203808404333/33867187500000 : ℚ), (-9836574719133/19414062500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-4/7 : ℚ), (-2/3 : ℚ)]
          pairUpper := ![(-1853/2816 : ℚ), (5/208 : ℚ), (-5/256 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1294304594647/2500000000000 : ℚ),(5177218378589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855293791147/5000000000000 : ℚ),(342117516459/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1315501642599/2000000000000 : ℚ),(1644377053249/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40636058523/125000000000 : ℚ),(3250884681841/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(197718647811/625000000000 : ℚ),(3163498364977/10000000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(199300141/10000000000000 : ℚ),(99650071/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-67291016087007/200000000000000 : ℚ), (-17/10 : ℚ), (-31473421693349/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-38946242678931/40000000000000 : ℚ), (27/10 : ℚ), (-4827358130787/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-165455691162071/281562500000000 : ℚ), (77597747300519/8670000000000000 : ℚ), (229230138550063/7855000000000000 : ℚ)]
          pairSlope := ![(-10407192272279/7039062500000 : ℚ), (-50198994412567/135468750000000 : ℚ), (-6191776464909/30683593750000 : ℚ)]
          pairLower := ![(-71/80 : ℚ), (-4/7 : ℚ), (-11/24 : ℚ)]
          pairUpper := ![(-709/1408 : ℚ), (5/208 : ℚ), (113/896 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1979147531969/10000000000000 : ℚ),(197914753197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231422218333/2500000000000 : ℚ),(925688873333/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1803066790691/5000000000000 : ℚ),(3606133581383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(279361002939/1250000000000 : ℚ),(2234888023513/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7245270037871/10000000000000 : ℚ),(452829377367/625000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1568619707537/10000000000000 : ℚ),(784309853769/5000000000000 : ℚ)⟩, ⟨(53132227/1250000000000 : ℚ),(425057817/10000000000000 : ℚ)⟩, ⟨(37331906661/10000000000000 : ℚ),(18665953331/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-26889208750219/80000000000000 : ℚ), (-7/4 : ℚ), (-12400909641327/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-76990352659451/80000000000000 : ℚ), (11/4 : ℚ), (-9409551172439/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-200767915923461/337875000000000 : ℚ), (37703106098003/4335000000000000 : ℚ), (438157196318879/15710000000000000 : ℚ)]
          pairSlope := ![(-62550848665327/42234375000000 : ℚ), (-12203808404333/33867187500000 : ℚ), (-5966675773023/30683593750000 : ℚ)]
          pairLower := ![(-71/80 : ℚ), (-4/7 : ℚ), (-11/24 : ℚ)]
          pairUpper := ![(-709/1408 : ℚ), (5/208 : ℚ), (113/896 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1920657767871/10000000000000 : ℚ),(30010277623/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885779260093/10000000000000 : ℚ),(442889630047/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(87489037113/250000000000 : ℚ),(3499561484521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534633589343/2500000000000 : ℚ),(2138534357373/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7202163806151/10000000000000 : ℚ),(900270475769/1250000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(757861509197/5000000000000 : ℚ),(303144603679/2000000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(841508877/250000000000 : ℚ),(33660355081/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-90036734166521/200000000000000 : ℚ), (-17/10 : ℚ), (-24250323383831/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-233916146047251/200000000000000 : ℚ), (27/10 : ℚ), (-102413878887771/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-142197531100271/286875000000000 : ℚ), (2590830061647/102500000000000 : ℚ), (2814482093727/114500000000000 : ℚ)]
          pairSlope := ![(-23535425913131/17929687500000 : ℚ), (-2217252399019/12812500000000 : ℚ), (-4841350062483/17890625000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-95/224 : ℚ), (-49/96 : ℚ)]
          pairUpper := ![(-685/1408 : ℚ), (1/8 : ℚ), (11/128 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(264813924019/1000000000000 : ℚ),(2648139240191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142648961081/2000000000000 : ℚ),(356622402703/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1082945120589/2500000000000 : ℚ),(4331780482357/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59267291023/312500000000 : ℚ),(1896553312737/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(1627035717423/10000000000000 : ℚ),(101689732339/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(57173840581/400000000000 : ℚ),(714673007263/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-36172836988467/80000000000000 : ℚ), (-7/4 : ℚ), (-9508901115599/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-92982847064789/80000000000000 : ℚ), (11/4 : ℚ), (-39733005217873/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2292632720155541/4590000000000000 : ℚ), (29588195270803/1230000000000000 : ℚ), (10842847728337/458000000000000 : ℚ)]
          pairSlope := ![(-23489320277819/17929687500000 : ℚ), (-1277397538781/7687500000000 : ℚ), (-936907200039/3578125000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-95/224 : ℚ), (-49/96 : ℚ)]
          pairUpper := ![(-685/1408 : ℚ), (1/8 : ℚ), (11/128 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(2583774070603/10000000000000 : ℚ),(645943517651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679207222541/10000000000000 : ℚ),(339603611271/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(4226493048399/10000000000000 : ℚ),(10566232621/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1806045691721/10000000000000 : ℚ),(903022845861/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(393308505081/2500000000000 : ℚ),(62929360813/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(137876982747/1000000000000 : ℚ),(1378769827471/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-27969797671449/200000000000000 : ℚ), (-17/10 : ℚ), (-10425419062069/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-4481651498229/8000000000000 : ℚ), (27/10 : ℚ), (-60189602252517/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13688263411557451/51045000000000000 : ℚ), (2590830061647/102500000000000 : ℚ), (802670419439/28251953125000 : ℚ)]
          pairSlope := ![(-747156325993/797578125000 : ℚ), (-2217252399019/12812500000000 : ℚ), (-3222391248741/56503906250000 : ℚ)]
          pairLower := ![(-1819/2560 : ℚ), (-95/224 : ℚ), (-247/768 : ℚ)]
          pairUpper := ![(-245/704 : ℚ), (1/8 : ℚ), (97/448 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76657493103/2500000000000 : ℚ),(306629972413/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(2074838656587/10000000000000 : ℚ),(518709664147/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222924452787/2000000000000 : ℚ),(8707986437/78125000000 : ℚ)⟩]
          lowerPowers := ![⟨(3974663632671/10000000000000 : ℚ),(124208238521/312500000000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(467526766377/10000000000000 : ℚ),(233763383189/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(578498514521/10000000000000 : ℚ),(289249257261/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(32126472347/2000000000000 : ℚ),(20079045217/1250000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-10996380202231/80000000000000 : ℚ), (-7/4 : ℚ), (-4024546819661/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-43583119844363/80000000000000 : ℚ), (11/4 : ℚ), (-22989246602971/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4551950330855769/17015000000000000 : ℚ), (29588195270803/1230000000000000 : ℚ), (35066870264921/1315000000000000 : ℚ)]
          pairSlope := ![(-12314756671613/13292968750000 : ℚ), (-1277397538781/7687500000000 : ℚ), (-69907331277/1284179687500 : ℚ)]
          pairLower := ![(-1819/2560 : ℚ), (-95/224 : ℚ), (-247/768 : ℚ)]
          pairUpper := ![(-245/704 : ℚ), (1/8 : ℚ), (97/448 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143733814987/5000000000000 : ℚ),(11498705199/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3869240043/19531250000 : ℚ),(1981050902017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26124143867/250000000000 : ℚ),(1044965754681/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1953664667051/5000000000000 : ℚ),(3907329334103/10000000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(441746651701/10000000000000 : ℚ),(220873325851/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(548759332753/10000000000000 : ℚ),(274379666377/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(29760328889/2000000000000 : ℚ),(74400822223/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 0 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-775464938703/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (11721000778677/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(20735441090787/740000000000000 : ℚ), (36193960702091/1061000000000000 : ℚ), (1404047990757/155000000000000 : ℚ)]
        pairSlope := ![(-12289045378209/23125000000000 : ℚ), (285605768984627/663125000000000 : ℚ), (240347503407/605468750000 : ℚ)]
        pairLower := ![(-23/32 : ℚ), (-1/13 : ℚ), (-1/44 : ℚ)]
        pairUpper := ![(5/96 : ℚ), (73/112 : ℚ), (19/32 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22807792313/10000000000000 : ℚ),(11403896157/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8682222799/400000000000 : ℚ),(27131946247/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1965092257/2000000000000 : ℚ),(4912730643/5000000000000 : ℚ)⟩, ⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3428362077/10000000000000 : ℚ),(1714181039/5000000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-285290231293/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (4266475258991/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(2036725001399/74000000000000 : ℚ), (88337702152029/2652500000000000 : ℚ), (4784936364211/542500000000000 : ℚ)]
        pairSlope := ![(-6044518977723/11562500000000 : ℚ), (279646875608919/663125000000000 : ℚ), (6556734331411/16953125000000 : ℚ)]
        pairLower := ![(-23/32 : ℚ), (-1/13 : ℚ), (-1/44 : ℚ)]
        pairUpper := ![(5/96 : ℚ), (73/112 : ℚ), (19/32 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10188936831/5000000000000 : ℚ),(20377873663/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19393069359/1000000000000 : ℚ),(193930693591/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(8642826227/10000000000000 : ℚ),(2160706557/2500000000000 : ℚ)⟩, ⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(2957478669/10000000000000 : ℚ),(295747867/1000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
    )
    (.split 0 (1/8 : ℚ)
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-7717035431179/200000000000000 : ℚ), (-17/10 : ℚ), (-113916607489/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-49804060597461/200000000000000 : ℚ), (27/10 : ℚ), (-1930283492697/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-241026482222797/4657500000000000 : ℚ), (21305315452619/305000000000000 : ℚ), (278110809022931/6870000000000000 : ℚ)]
            pairSlope := ![(-19784340985277/36386718750000 : ℚ), (176024733629/953125000000 : ℚ), (37473920099/3354492187500 : ℚ)]
            pairLower := ![(-47/74 : ℚ), (-1/4 : ℚ), (-13/44 : ℚ)]
            pairUpper := ![(-139/1408 : ℚ), (41/80 : ℚ), (161/512 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(226971630327/10000000000000 : ℚ),(28371453791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4188110569/2500000000000 : ℚ),(16752442277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(922297418471/10000000000000 : ℚ),(115287177309/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178729953027/10000000000000 : ℚ),(44682488257/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2935881843667/10000000000000 : ℚ),(733970460917/2500000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(18590660891/500000000000 : ℚ),(371813217821/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(19271379007/10000000000000 : ℚ),(301115297/156250000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(219973809/5000000000 : ℚ),(439947618001/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-592494929059/16000000000000 : ℚ), (-7/4 : ℚ), (-208353214577/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-18916844900437/80000000000000 : ℚ), (11/4 : ℚ), (-698624894693/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-591352813506449/11643750000000000 : ℚ), (40878923650581/610000000000000 : ℚ), (655232418349117/17175000000000000 : ℚ)]
            pairSlope := ![(-193517327930179/363867187500000 : ℚ), (136998503171/762500000000 : ℚ), (179840858549/16772460937500 : ℚ)]
            pairLower := ![(-47/74 : ℚ), (-1/4 : ℚ), (-13/44 : ℚ)]
            pairUpper := ![(-139/1408 : ℚ), (41/80 : ℚ), (161/512 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(42321066361/2000000000000 : ℚ),(105802665903/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3720593117/2500000000000 : ℚ),(14882372469/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(859856586383/10000000000000 : ℚ),(53741036649/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158778385157/10000000000000 : ℚ),(79389192579/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2869999889831/10000000000000 : ℚ),(358749986229/1250000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(349823804397/10000000000000 : ℚ),(174911902199/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17164588649/10000000000000 : ℚ),(343291773/200000000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(415220480233/10000000000000 : ℚ),(207610240117/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-8249925471/200000000000000 : ℚ), (-17/10 : ℚ), (-118502043269/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-670864523427/200000000000000 : ℚ), (27/10 : ℚ), (3591616596381/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1233091009880719/68950000000000000 : ℚ), (21305315452619/305000000000000 : ℚ), (688719216669901/37390000000000000 : ℚ)]
            pairSlope := ![(-474981159967897/2154687500000000 : ℚ), (176024733629/953125000000 : ℚ), (12738423143259/58421875000000 : ℚ)]
            pairLower := ![(-67/148 : ℚ), (-1/4 : ℚ), (-7/88 : ℚ)]
            pairUpper := ![(27/352 : ℚ), (41/80 : ℚ), (289/640 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(48528973/2000000000000 : ℚ),(121322433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(871338553/2500000000000 : ℚ),(3485354213/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(124234171/100000000000 : ℚ),(12423417101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66511418451/10000000000000 : ℚ),(16627854613/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(147097519309/1250000000000 : ℚ),(1176780154473/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9750277401/10000000000000 : ℚ),(4875138701/5000000000000 : ℚ)⟩, ⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(1168794732567/10000000000000 : ℚ),(146099341571/1250000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-2790201999/80000000000000 : ℚ), (-7/4 : ℚ), (-42105855243/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-224491679533/80000000000000 : ℚ), (11/4 : ℚ), (1262660010711/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(295122705779289/17237500000000000 : ℚ), (40878923650581/610000000000000 : ℚ), (32957277609423/1869500000000000 : ℚ)]
            pairSlope := ![(-456851569997383/2154687500000000 : ℚ), (136998503171/762500000000 : ℚ), (12251432769829/58421875000000 : ℚ)]
            pairLower := ![(-67/148 : ℚ), (-1/4 : ℚ), (-7/88 : ℚ)]
            pairUpper := ![(27/352 : ℚ), (41/80 : ℚ), (289/640 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(199300141/10000000000000 : ℚ),(99650071/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3007561087/10000000000000 : ℚ),(23496571/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(10204167251/10000000000000 : ℚ),(2551041813/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147872737/200000000000 : ℚ),(57393636851/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1131060901843/10000000000000 : ℚ),(282765225461/2500000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4287735937/5000000000000 : ℚ),(2744151/3200000000 : ℚ)⟩, ⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(561622041009/5000000000000 : ℚ),(1123244082019/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-1767099908031/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-19687136132943/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-146808720459737/2186000000000000 : ℚ), (110047385318977/2815000000000000 : ℚ), (83155871087729/1610000000000000 : ℚ)]
            pairSlope := ![(-3323552531189/5336914062500 : ℚ), (-7944502038369/70375000000000 : ℚ), (1537988557923/20125000000000 : ℚ)]
            pairLower := ![(-13/19 : ℚ), (-2/5 : ℚ), (-11/40 : ℚ)]
            pairUpper := ![(-79/704 : ℚ), (39/184 : ℚ), (19/48 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10394705341/2000000000000 : ℚ),(25986763353/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182288297527/5000000000000 : ℚ),(72915319011/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1794660618931/5000000000000 : ℚ),(3589321237863/10000000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩, ⟨(153168083271/5000000000000 : ℚ),(306336166543/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13618114179/5000000000000 : ℚ),(27236228359/10000000000000 : ℚ)⟩, ⟨(151658346567/10000000000000 : ℚ),(18957293321/1250000000000 : ℚ)⟩, ⟨(818999019183/10000000000000 : ℚ),(51187438699/625000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-660100243639/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-7276309028747/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5062866093813953/76510000000000000 : ℚ), (834289908549/22520000000000 : ℚ), (78889098505187/1610000000000000 : ℚ)]
            pairSlope := ![(-730965627059657/1195468750000000 : ℚ), (-7640810507707/70375000000000 : ℚ), (371045199423/5031250000000 : ℚ)]
            pairLower := ![(-13/19 : ℚ), (-2/5 : ℚ), (-11/40 : ℚ)]
            pairUpper := ![(-79/704 : ℚ), (39/184 : ℚ), (19/48 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47150017401/10000000000000 : ℚ),(23575008701/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5167833117/156250000000 : ℚ),(330741319489/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(880464448973/2500000000000 : ℚ),(3521857795893/10000000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩, ⟨(143593543341/5000000000000 : ℚ),(287187086683/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(24414604219/10000000000000 : ℚ),(1220730211/500000000000 : ℚ)⟩, ⟨(140339089979/10000000000000 : ℚ),(7016954499/500000000000 : ℚ)⟩, ⟨(390957009623/5000000000000 : ℚ),(781914019247/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-303295337019/200000000000000 : ℚ), (-17/10 : ℚ), (-26702807759/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-6490332412083/200000000000000 : ℚ), (27/10 : ℚ), (-281088607617/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(33587639559997/35390000000000000 : ℚ), (21001601634331/646562500000000 : ℚ), (420989124895193/11785000000000000 : ℚ)]
            pairSlope := ![(-184706100968059/552968750000000 : ℚ), (1776447280739/129312500000000 : ℚ), (3453112228053/18414062500000 : ℚ)]
            pairLower := ![(-10/19 : ℚ), (-43/160 : ℚ), (-199/1280 : ℚ)]
            pairUpper := ![(1/352 : ℚ), (27/92 : ℚ), (11/24 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785376697/10000000000000 : ℚ),(392688349/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(30047835241/2500000000000 : ℚ),(24038268193/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26026722927/10000000000000 : ℚ),(1626670183/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(883761914391/5000000000000 : ℚ),(1767523828783/10000000000000 : ℚ)⟩, ⟨(143949738817/5000000000000 : ℚ),(57579895527/2000000000000 : ℚ)⟩, ⟨(32840245313/5000000000000 : ℚ),(65680490627/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33287/250000000000 : ℚ),(1331481/10000000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-109658053789/80000000000000 : ℚ), (-7/4 : ℚ), (-9229729527/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-464356510409/16000000000000 : ℚ), (11/4 : ℚ), (-480645738023/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4065723980153/4423750000000000 : ℚ), (315404528774083/10345000000000000 : ℚ), (803916443422361/23570000000000000 : ℚ)]
            pairSlope := ![(-178872524269989/552968750000000 : ℚ), (1698175347963/129312500000000 : ℚ), (1665489467193/9207031250000 : ℚ)]
            pairLower := ![(-10/19 : ℚ), (-43/160 : ℚ), (-199/1280 : ℚ)]
            pairUpper := ![(1/352 : ℚ), (27/92 : ℚ), (11/24 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659266393/10000000000000 : ℚ),(329633197/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(105535570547/10000000000000 : ℚ),(26383892637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10923766773/5000000000000 : ℚ),(21847533547/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(68467991599/400000000000 : ℚ),(213962473747/1250000000000 : ℚ)⟩, ⟨(33699100869/1250000000000 : ℚ),(269592806953/10000000000000 : ℚ)⟩, ⟨(5984371467/1000000000000 : ℚ),(59843714671/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(993133/10000000000000 : ℚ),(496567/5000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (3/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-4140381741/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (-1197318991869/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-269464829537369/3374000000000000 : ℚ), (54518840049871/1969000000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-778362707568577/1054375000000000 : ℚ), (1958510206503/76914062500000 : ℚ), (1223769951891/2968750000000 : ℚ)]
          pairLower := ![(-13/17 : ℚ), (-7/29 : ℚ), (0 : ℚ)]
          pairUpper := ![(-17/152 : ℚ), (37/128 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304439833/5000000000000 : ℚ),(608879667/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22172573923/10000000000000 : ℚ),(5543143481/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1211643821817/2500000000000 : ℚ),(4846575287269/10000000000000 : ℚ)⟩, ⟨(215422029813/10000000000000 : ℚ),(107711014907/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(2699195867/1000000000000 : ℚ),(26991958671/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-7121890241/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (-130414097/25600000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-133419575071331/1687000000000000 : ℚ), (127608855145741/4922500000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-1536772514731959/2108750000000000 : ℚ), (1867010130633/76914062500000 : ℚ), (29807117203/74218750000 : ℚ)]
          pairLower := ![(-13/17 : ℚ), (-7/29 : ℚ), (0 : ℚ)]
          pairUpper := ![(-17/152 : ℚ), (37/128 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127176611/2500000000000 : ℚ),(101741289/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18524729687/10000000000000 : ℚ),(2315591211/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4782001247253/10000000000000 : ℚ),(2391000623627/5000000000000 : ℚ)⟩, ⟨(200643509619/10000000000000 : ℚ),(10032175481/500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(604790103/250000000000 : ℚ),(24191604121/10000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-1008550605631/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (-13830179120667/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-137964235102263/890000000000000 : ℚ), (39893131851/1750000000000 : ℚ), (-610623038933/92500000000000 : ℚ)]
          pairSlope := ![(-492193404657/556250000000 : ℚ), (-1119525523911/8750000000000 : ℚ), (2447407068307/5781250000000 : ℚ)]
          pairLower := ![(-29/36 : ℚ), (-3/8 : ℚ), (1/64 : ℚ)]
          pairUpper := ![(-3/16 : ℚ), (19/136 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5932650621/2000000000000 : ℚ),(14831626553/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200089397/7812500000 : ℚ),(256114428161/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(87152102413/156250000000 : ℚ),(5577734554433/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(12303245177/2500000000000 : ℚ),(49212980709/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-372851633193/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (-5058781975599/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-34339827907547/222500000000000 : ℚ), (15078449846531/700000000000000 : ℚ), (-1190234665393/185000000000000 : ℚ)]
          pairSlope := ![(-6094781936541/6953125000000 : ℚ), (-10697840507223/87500000000000 : ℚ), (2384461480307/5781250000000 : ℚ)]
          pairLower := ![(-29/36 : ℚ), (-3/8 : ℚ), (1/64 : ℚ)]
          pairUpper := ![(-3/16 : ℚ), (19/136 : ℚ), (19/32 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3329032439/1250000000000 : ℚ),(26632259513/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114972317627/5000000000000 : ℚ),(45988927051/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1103551518711/2000000000000 : ℚ),(1379439398389/2500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(2230028477/500000000000 : ℚ),(44600569541/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-7726961350311/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-9968876977923/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3113448531683567/20430000000000000 : ℚ), (77597747300519/8670000000000000 : ℚ), (75074626359901/1495000000000000 : ℚ)]
          pairSlope := ![(-13486911331993/15960937500000 : ℚ), (-50198994412567/135468750000000 : ℚ), (123963858403/1167968750000 : ℚ)]
          pairLower := ![(-31/40 : ℚ), (-4/7 : ℚ), (-1/4 : ℚ)]
          pairUpper := ![(-137/704 : ℚ), (5/208 : ℚ), (187/448 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1818108553/80000000000 : ℚ),(113631784563/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(461522082311/5000000000000 : ℚ),(923044164623/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2512375797761/5000000000000 : ℚ),(5024751595523/10000000000000 : ℚ)⟩, ⟨(551743565691/2500000000000 : ℚ),(441394852553/2000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(12042020207/1000000000000 : ℚ),(120420202071/10000000000000 : ℚ)⟩, ⟨(53132227/1250000000000 : ℚ),(425057817/10000000000000 : ℚ)⟩, ⟨(945195618677/10000000000000 : ℚ),(472597809339/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-2966355692997/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-18932611752747/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1031891563335469/6810000000000000 : ℚ), (37703106098003/4335000000000000 : ℚ), (28531703922367/598000000000000 : ℚ)]
          pairSlope := ![(-17783926992689/21281250000000 : ℚ), (-12203808404333/33867187500000 : ℚ), (4786764359041/46718750000000 : ℚ)]
          pairLower := ![(-31/40 : ℚ), (-4/7 : ℚ), (-1/4 : ℚ)]
          pairUpper := ![(-137/704 : ℚ), (5/208 : ℚ), (187/448 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105941274749/5000000000000 : ℚ),(211882549499/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53785828843/625000000000 : ℚ),(860573261489/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2480559714281/5000000000000 : ℚ),(4961119428563/10000000000000 : ℚ)⟩, ⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(22191504293/2000000000000 : ℚ),(55478760733/5000000000000 : ℚ)⟩, ⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(904794348983/10000000000000 : ℚ),(113099293623/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-303295337019/200000000000000 : ℚ), (-17/10 : ℚ), (-1202929123451/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-6490332412083/200000000000000 : ℚ), (27/10 : ℚ), (-15453296349561/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3318237046283/98554687500000 : ℚ), (2590830061647/102500000000000 : ℚ), (11266309235503/341875000000000 : ℚ)]
          pairSlope := ![(-2390995850089/4927734375000 : ℚ), (-2217252399019/12812500000000 : ℚ), (9222299275469/42734375000000 : ℚ)]
          pairLower := ![(-779/1280 : ℚ), (-95/224 : ℚ), (-17/128 : ℚ)]
          pairUpper := ![(-25/352 : ℚ), (1/8 : ℚ), (107/224 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7076053667/2000000000000 : ℚ),(2211266771/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(30047835241/2500000000000 : ℚ),(24038268193/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286172154621/10000000000000 : ℚ),(143086077311/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2616279978211/10000000000000 : ℚ),(654069994553/2500000000000 : ℚ)⟩, ⟨(493348814691/5000000000000 : ℚ),(986697629383/10000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(7920869023/10000000000000 : ℚ),(247527157/312500000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1360399771291/10000000000000 : ℚ),(340099942823/2500000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-109658053789/80000000000000 : ℚ), (-7/4 : ℚ), (-446165356571/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-464356510409/16000000000000 : ℚ), (11/4 : ℚ), (-5670962058377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2492650504862293/75690000000000000 : ℚ), (29588195270803/1230000000000000 : ℚ), (17262569995409/547000000000000 : ℚ)]
          pairSlope := ![(-27996950700323/59132812500000 : ℚ), (-1277397538781/7687500000000 : ℚ), (8905789135761/42734375000000 : ℚ)]
          pairLower := ![(-779/1280 : ℚ), (-95/224 : ℚ), (-17/128 : ℚ)]
          pairUpper := ![(-25/352 : ℚ), (1/8 : ℚ), (107/224 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31868954039/10000000000000 : ℚ),(796723851/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(105535570547/10000000000000 : ℚ),(26383892637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257771002653/10000000000000 : ℚ),(128885501327/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(510423413679/2000000000000 : ℚ),(638029267099/2500000000000 : ℚ)⟩, ⟨(189054865927/2000000000000 : ℚ),(236318582409/2500000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3469866001/5000000000000 : ℚ),(6939732003/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1311062326921/10000000000000 : ℚ),(655531163461/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-18447307739963/200000000000000 : ℚ), (-17/10 : ℚ), (-203513950851/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-86212164366657/200000000000000 : ℚ), (27/10 : ℚ), (5048589269223/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-137557805458399/1870000000000000 : ℚ), (-12244569071029/158750000000000 : ℚ), (3183029968501/125156250000000 : ℚ)]
          pairSlope := ![(-8290415061033/14609375000000 : ℚ), (12823158865587/19843750000000 : ℚ), (1665043506731/7822265625000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/8 : ℚ), (-19/176 : ℚ)]
          pairUpper := ![(-53/384 : ℚ), (155/224 : ℚ), (59/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1197140887/2000000000000 : ℚ),(1496426109/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(319304312469/2000000000000 : ℚ),(798260781173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46746196937/5000000000000 : ℚ),(747939151/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(47626705631/10000000000000 : ℚ),(1488334551/312500000000 : ℚ)⟩, ⟨(3700206277113/10000000000000 : ℚ),(1850103138557/5000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-7196910067337/80000000000000 : ℚ), (-7/4 : ℚ), (-73039914049/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-33278323069893/80000000000000 : ℚ), (11/4 : ℚ), (1792734227559/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-135174955938111/1870000000000000 : ℚ), (-96624372146713/1270000000000000 : ℚ), (19490366396573/801000000000000 : ℚ)]
          pairSlope := ![(-8108011400559/14609375000000 : ℚ), (5039800335339/7937500000000 : ℚ), (160406959867/782226562500 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/8 : ℚ), (-19/176 : ℚ)]
          pairUpper := ![(-53/384 : ℚ), (155/224 : ℚ), (59/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1304284179/2500000000000 : ℚ),(5217136717/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1512651048631/10000000000000 : ℚ),(189081381079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40743959717/5000000000000 : ℚ),(16297583887/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(43136785053/10000000000000 : ℚ),(21568392527/5000000000000 : ℚ)⟩, ⟨(726540979721/2000000000000 : ℚ),(1816352449303/5000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-622206857921/40000000000000 : ℚ), (-17/10 : ℚ), (-3249183614463/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-5621821963263/40000000000000 : ℚ), (27/10 : ℚ), (28888690836069/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1074968266107/430000000000000 : ℚ), (-1225611827674957/7370000000000000 : ℚ), (-1580089302889/225000000000000 : ℚ)]
          pairSlope := ![(-804792700593/3359375000000 : ℚ), (93936172044533/115156250000000 : ℚ), (2492004403757/7031250000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (47/208 : ℚ), (7/352 : ℚ)]
          pairUpper := ![(1/96 : ℚ), (41/56 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95564223953/10000000000000 : ℚ),(47782111977/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(32533691917/625000000000 : ℚ),(520539070673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534975756223/10000000000000 : ℚ),(8358996191/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(254741391/10000000000000 : ℚ),(15921337/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(2222479/500000000000 : ℚ),(44449581/10000000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-1174363498221/80000000000000 : ℚ), (-7/4 : ℚ), (-1227499813677/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-2099687372013/16000000000000 : ℚ), (11/4 : ℚ), (10798286449247/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1031136027657/430000000000000 : ℚ), (-76090853361073/460625000000000 : ℚ), (-255295509107/37500000000000 : ℚ)]
          pairSlope := ![(-1544422051029/6718750000000 : ℚ), (92713639475093/115156250000000 : ℚ), (1609651061029/4687500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (47/208 : ℚ), (7/352 : ℚ)]
          pairUpper := ![(1/96 : ℚ), (41/56 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43839279059/5000000000000 : ℚ),(87678558119/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(477201675457/10000000000000 : ℚ),(238600837729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(245415601119/5000000000000 : ℚ),(490831202239/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(104712201/5000000000000 : ℚ),(209424403/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2211231/625000000000 : ℚ),(35379697/10000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-5770469011/200000000000000 : ℚ)]
        slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (535663194147/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-7384584380293/290000000000000 : ℚ), (4868012760729/182500000000000 : ℚ), (15122958933657/590000000000000 : ℚ)]
        pairSlope := ![(-4445321888347/9062500000000 : ℚ), (574564111307/2851562500000 : ℚ), (1080255462531/3687500000000 : ℚ)]
        pairLower := ![(-5/8 : ℚ), (-15/128 : ℚ), (-1/12 : ℚ)]
        pairUpper := ![(-1/19 : ℚ), (29/64 : ℚ), (17/32 : ℚ)]
        anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6788787/400000000000 : ℚ),(42429919/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(495984439/500000000000 : ℚ),(9919688781/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(30618187721/10000000000000 : ℚ),(15309093861/5000000000000 : ℚ)⟩, ⟨(6097904801/5000000000000 : ℚ),(12195809603/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩] }
      { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-1938750573/80000000000000 : ℚ)]
        slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (35613317421/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-7225763122807/290000000000000 : ℚ), (4651201348351/182500000000000 : ℚ), (14598854568791/590000000000000 : ℚ)]
        pairSlope := ![(-8685417342811/18125000000000 : ℚ), (1106459026089/5703125000000 : ℚ), (2618132265747/9218750000000 : ℚ)]
        pairLower := ![(-5/8 : ℚ), (-15/128 : ℚ), (-1/12 : ℚ)]
        pairUpper := ![(-1/19 : ℚ), (29/64 : ℚ), (17/32 : ℚ)]
        anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69241091/5000000000000 : ℚ),(138482183/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8093935777/10000000000000 : ℚ),(4046967889/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(6876438363/2500000000000 : ℚ),(27505753453/10000000000000 : ℚ)⟩, ⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-18447307739963/200000000000000 : ℚ), (-17/10 : ℚ), (-66198340597/40000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (-86212164366657/200000000000000 : ℚ), (27/10 : ℚ), (-6857443688841/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-441275591690267/6310000000000000 : ℚ), (-3482470986191/821200000000000 : ℚ), (143407011011/5000000000000 : ℚ)]
            pairSlope := ![(-276884834681/492968750000 : ℚ), (50119381701819/128312500000000 : ℚ), (1208909669/87890625000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (1/92 : ℚ), (-45/176 : ℚ)]
            pairUpper := ![(-169/1280 : ℚ), (91/160 : ℚ), (9/32 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4867525043/5000000000000 : ℚ),(9735050087/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(319304312469/2000000000000 : ℚ),(798260781173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126989697941/10000000000000 : ℚ),(63494848971/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(12465591/2500000000000 : ℚ),(9972473/2000000000000 : ℚ)⟩, ⟨(251645740741/10000000000000 : ℚ),(125822870371/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5281255729/1250000000000 : ℚ),(42250045833/10000000000000 : ℚ)⟩, ⟨(2179153414617/10000000000000 : ℚ),(1089576707309/5000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-7196910067337/80000000000000 : ℚ), (-7/4 : ℚ), (-119865640689/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (-33278323069893/80000000000000 : ℚ), (11/4 : ℚ), (-491416406349/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-433495660437883/6310000000000000 : ℚ), (-42328905656519/10265000000000000 : ℚ), (5640587750027/210000000000000 : ℚ)]
            pairSlope := ![(-2707625045489/4929687500000 : ℚ), (1218129800267/3207812500000 : ℚ), (387406239539/29531250000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (1/92 : ℚ), (-45/176 : ℚ)]
            pairUpper := ![(-169/1280 : ℚ), (91/160 : ℚ), (9/32 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2140457869/2500000000000 : ℚ),(8561831477/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1512651048631/10000000000000 : ℚ),(189081381079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111685546897/10000000000000 : ℚ),(55842773449/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(39772553/10000000000000 : ℚ),(19886277/5000000000000 : ℚ)⟩, ⟨(117528875453/5000000000000 : ℚ),(235057750907/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(38182206417/10000000000000 : ℚ),(19091103209/5000000000000 : ℚ)⟩, ⟨(2118526381713/10000000000000 : ℚ),(1059263190857/5000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩] }
        )
        (.split 0 (1/8 : ℚ)
          (.split 3 (1/8 : ℚ)
            (.cell
              { offset := ![(-61629133736619/200000000000000 : ℚ), (-36047334172803/200000000000000 : ℚ), (-17/10 : ℚ), (-6041213056633/200000000000000 : ℚ)]
                slope := ![(-184247652416607/200000000000000 : ℚ), (-131447730837339/200000000000000 : ℚ), (27/10 : ℚ), (-42689251256031/200000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(-331213377129469/1930000000000000 : ℚ), (2478784741617/610000000000000 : ℚ), (405422295318983/50049000000000000 : ℚ)]
                pairSlope := ![(-6826213803981/9423828125000 : ℚ), (1235340888821/4765625000000 : ℚ), (-2365618404853/12218994140625 : ℚ)]
                pairLower := ![(-5/8 : ℚ), (-1/64 : ℚ), (-71/176 : ℚ)]
                pairUpper := ![(-795/2816 : ℚ), (59/128 : ℚ), (419/10240 : ℚ)]
                anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1060215710963/10000000000000 : ℚ),(265053927741/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88841368479/5000000000000 : ℚ),(177682736959/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(76069288679/312500000000 : ℚ),(2434217237729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395270844963/5000000000000 : ℚ),(790541689927/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩]
                upperPowers := ![⟨(164419413779/5000000000000 : ℚ),(328838827559/10000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1787178697/10000000000000 : ℚ),(893589349/5000000000000 : ℚ)⟩] }
              { offset := ![(-4917338720201/16000000000000 : ℚ), (-14238820539451/80000000000000 : ℚ), (-7/4 : ℚ), (-2308656361099/80000000000000 : ℚ)]
                slope := ![(-72727026450001/80000000000000 : ℚ), (-51372861805287/80000000000000 : ℚ), (11/4 : ℚ), (-16141113132551/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-327925160026269/1930000000000000 : ℚ), (2383455783987/610000000000000 : ℚ), (966481112181739/125122500000000000 : ℚ)]
                pairSlope := ![(-5361662247777/7539062500000 : ℚ), (1188437066037/4765625000000 : ℚ), (-2261150731961/12218994140625 : ℚ)]
                pairLower := ![(-5/8 : ℚ), (-1/64 : ℚ), (-71/176 : ℚ)]
                pairUpper := ![(-795/2816 : ℚ), (59/128 : ℚ), (419/10240 : ℚ)]
                anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1017058609959/10000000000000 : ℚ),(25426465249/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164904025791/10000000000000 : ℚ),(2576625403/156250000000 : ℚ)⟩]
                anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1167565041029/5000000000000 : ℚ),(2335130082059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73368696057/1000000000000 : ℚ),(733686960571/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩]
                upperPowers := ![⟨(308688048371/10000000000000 : ℚ),(77172012093/2500000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1523223679/10000000000000 : ℚ),(2380037/15625000000 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-61629133736619/200000000000000 : ℚ), (-7552783876969/200000000000000 : ℚ), (-17/10 : ℚ), (-576095593999/200000000000000 : ℚ)]
                slope := ![(-184247652416607/200000000000000 : ℚ), (-9826793817849/40000000000000 : ℚ), (27/10 : ℚ), (-9720752851989/200000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(-17047240542498737/393350000000000000 : ℚ), (2478784741617/610000000000000 : ℚ), (38304630130349/2857625000000000 : ℚ)]
                pairSlope := ![(-1139809355092683/3073046875000000 : ℚ), (1235340888821/4765625000000 : ℚ), (-495508847823/22325195312500 : ℚ)]
                pairLower := ![(-2447/5184 : ℚ), (-1/64 : ℚ), (-321/1408 : ℚ)]
                pairUpper := ![(-179/1408 : ℚ), (59/128 : ℚ), (911/5120 : ℚ)]
                anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(111070351131/5000000000000 : ℚ),(222140702263/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16943988057/10000000000000 : ℚ),(8471994029/5000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(909888316467/10000000000000 : ℚ),(227472079117/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180013941703/10000000000000 : ℚ),(22501742713/1250000000000 : ℚ)⟩]
                lowerPowers := ![⟨(658697842351/5000000000000 : ℚ),(1317395684703/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(184644518559/10000000000000 : ℚ),(1154028241/62500000000 : ℚ)⟩]
                upperPowers := ![⟨(38148372589/10000000000000 : ℚ),(3814837259/1000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(94552000773/10000000000000 : ℚ),(47276000387/5000000000000 : ℚ)⟩] }
              { offset := ![(-4917338720201/16000000000000 : ℚ), (-2898265577463/80000000000000 : ℚ), (-7/4 : ℚ), (-210779877193/80000000000000 : ℚ)]
                slope := ![(-72727026450001/80000000000000 : ℚ), (-18654893408239/80000000000000 : ℚ), (11/4 : ℚ), (-703791946429/16000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-8272399091207599/196675000000000000 : ℚ), (2383455783987/610000000000000 : ℚ), (44251892734019/3572031250000000 : ℚ)]
                pairSlope := ![(-549948612433671/1536523437500000 : ℚ), (1188437066037/4765625000000 : ℚ), (-466149073643/22325195312500 : ℚ)]
                pairLower := ![(-2447/5184 : ℚ), (-1/64 : ℚ), (-321/1408 : ℚ)]
                pairUpper := ![(-179/1408 : ℚ), (59/128 : ℚ), (911/5120 : ℚ)]
                anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(207018969817/10000000000000 : ℚ),(103509484909/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1881963189/1250000000000 : ℚ),(15055705513/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(423974850187/5000000000000 : ℚ),(6783597603/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159952715097/10000000000000 : ℚ),(79976357549/5000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(253772571829/2000000000000 : ℚ),(634431429573/5000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(34297426499/2000000000000 : ℚ),(10717945781/625000000000 : ℚ)⟩]
                upperPowers := ![⟨(34410305983/10000000000000 : ℚ),(537661031/156250000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(86732755469/10000000000000 : ℚ),(8673275547/1000000000000 : ℚ)⟩] }
            )
          )
          (.cell
            { offset := ![(-61629133736619/200000000000000 : ℚ), (-18447307739963/200000000000000 : ℚ), (-17/10 : ℚ), (-677931095633/40000000000000 : ℚ)]
              slope := ![(-184247652416607/200000000000000 : ℚ), (-86212164366657/200000000000000 : ℚ), (27/10 : ℚ), (-29668888415079/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-114049171172103/1310000000000000 : ℚ), (19368238212893/1561250000000000 : ℚ), (59377508828157/1832500000000000 : ℚ)]
              pairSlope := ![(-30143941288021/51171875000000 : ℚ), (174662344233/3122500000000 : ℚ), (-624904779673/5726562500000 : ℚ)]
              pairLower := ![(-5/8 : ℚ), (-11/80 : ℚ), (-61/160 : ℚ)]
              pairUpper := ![(-225/1408 : ℚ), (41/156 : ℚ), (49/256 : ℚ)]
              anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24923937339/2500000000000 : ℚ),(99695749357/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(319304312469/2000000000000 : ℚ),(798260781173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274711929769/5000000000000 : ℚ),(549423859539/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(740059437643/10000000000000 : ℚ),(185014859411/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(70740093731/10000000000000 : ℚ),(17685023433/2500000000000 : ℚ)⟩, ⟨(54213817971/2000000000000 : ℚ),(4235454529/156250000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩] }
            { offset := ![(-4917338720201/16000000000000 : ℚ), (-7196910067337/80000000000000 : ℚ), (-7/4 : ℚ), (-256314473049/16000000000000 : ℚ)]
              slope := ![(-72727026450001/80000000000000 : ℚ), (-33278323069893/80000000000000 : ℚ), (11/4 : ℚ), (-11098611578549/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-112201876659559/1310000000000000 : ℚ), (143779091104729/12490000000000000 : ℚ), (112258316677111/3665000000000000 : ℚ)]
              pairSlope := ![(-29493914166211/51171875000000 : ℚ), (2055875270553/39031250000000 : ℚ), (-299603043961/2863281250000 : ℚ)]
              pairLower := ![(-5/8 : ℚ), (-11/80 : ℚ), (-61/160 : ℚ)]
              pairUpper := ![(-225/1408 : ℚ), (41/156 : ℚ), (49/256 : ℚ)]
              anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9154088323/1000000000000 : ℚ),(91540883231/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1512651048631/10000000000000 : ℚ),(189081381079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(504482344479/10000000000000 : ℚ),(3153014653/62500000000 : ℚ)⟩]
              lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(28208960669/400000000000 : ℚ),(352612008363/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(12908465541/2000000000000 : ℚ),(32271163853/5000000000000 : ℚ)⟩, ⟨(6338740449/250000000000 : ℚ),(253549617961/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩] }
          )
        )
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-622206857921/40000000000000 : ℚ), (-17/10 : ℚ), (-674552913/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-5621821963263/40000000000000 : ℚ), (27/10 : ℚ), (381985063569/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1078705694329/230000000000000 : ℚ), (2812217511143/1010000000000000 : ℚ), (88626257498967/2170000000000000 : ℚ)]
          pairSlope := ![(-11801313065443/50312500000000 : ℚ), (1405543600729/3156250000000 : ℚ), (5413091643333/67812500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-1/160 : ℚ), (-85/352 : ℚ)]
          pairUpper := ![(7/352 : ℚ), (5/8 : ℚ), (3/8 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24799739/2500000000000 : ℚ),(99198957/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(32533691917/625000000000 : ℚ),(520539070673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7073797473/10000000000000 : ℚ),(3536898737/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(699449/625000000000 : ℚ),(2238237/2000000000000 : ℚ)⟩, ⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(254741391/10000000000000 : ℚ),(15921337/625000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-1174363498221/80000000000000 : ℚ), (-7/4 : ℚ), (-224392257/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-2099687372013/16000000000000 : ℚ), (11/4 : ℚ), (25144790539/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1034257417249/230000000000000 : ℚ), (2746675552407/1010000000000000 : ℚ), (20948690950829/542500000000000 : ℚ)]
          pairSlope := ![(-566192360789/2515625000000 : ℚ), (1372899284451/3156250000000 : ℚ), (2601597809921/33906250000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-1/160 : ℚ), (-85/352 : ℚ)]
          pairUpper := ![(7/352 : ℚ), (5/8 : ℚ), (3/8 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8014009/1000000000000 : ℚ),(80140091/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(477201675457/10000000000000 : ℚ),(238600837729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2857362561/5000000000000 : ℚ),(5714725123/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2170751/2500000000000 : ℚ),(1736601/2000000000000 : ℚ)⟩, ⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(104712201/5000000000000 : ℚ),(209424403/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-18447307739963/200000000000000 : ℚ), (-17/10 : ℚ), (-3365574598861/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-86212164366657/200000000000000 : ℚ), (27/10 : ℚ), (-5907200677263/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-219647163268831/2030000000000000 : ℚ), (58401706570411/2440000000000000 : ℚ), (223170927024907/4442500000000000 : ℚ)]
          pairSlope := ![(-154355495503/247802734375 : ℚ), (-3988203585821/152500000000000 : ℚ), (-4083994806969/138828125000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-31/112 : ℚ), (-17/48 : ℚ)]
          pairUpper := ![(-271/1408 : ℚ), (47/208 : ℚ), (275/896 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494937441/50000000000 : ℚ),(98987488201/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(319304312469/2000000000000 : ℚ),(798260781173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68370378209/1250000000000 : ℚ),(546963025673/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(606541815427/10000000000000 : ℚ),(151635453857/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(58446690113/5000000000000 : ℚ),(116893380227/10000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(206032936119/5000000000000 : ℚ),(412065872239/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-7196910067337/80000000000000 : ℚ), (-7/4 : ℚ), (-254459958667/16000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-33278323069893/80000000000000 : ℚ), (11/4 : ℚ), (-11047442934187/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-649383027125197/6090000000000000 : ℚ), (409046620627/18300000000000 : ℚ), (168975766189109/3554000000000000 : ℚ)]
          pairSlope := ![(-29019745544207/47578125000000 : ℚ), (-14219486281/571875000000 : ℚ), (-3936051352359/138828125000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-31/112 : ℚ), (-17/48 : ℚ)]
          pairUpper := ![(-271/1408 : ℚ), (47/208 : ℚ), (275/896 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18175711333/2000000000000 : ℚ),(45439278333/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1512651048631/10000000000000 : ℚ),(189081381079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31384781063/625000000000 : ℚ),(502156497009/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(2249474973/39062500000 : ℚ),(575865593089/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(107648566069/10000000000000 : ℚ),(10764856607/1000000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(388434576309/10000000000000 : ℚ),(38843457631/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-622206857921/40000000000000 : ℚ), (-17/10 : ℚ), (-44197240009/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-5621821963263/40000000000000 : ℚ), (27/10 : ℚ), (-1930190956353/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13741627535579/1410000000000000 : ℚ), (25098037567/1500000000000 : ℚ), (143688269399929/4000000000000000 : ℚ)]
          pairSlope := ![(-736825547491/2753906250000 : ℚ), (92147695003/937500000000 : ℚ), (14727310428873/125000000000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-29/224 : ℚ), (-19/96 : ℚ)]
          pairUpper := ![(-13/352 : ℚ), (17/52 : ℚ), (89/224 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(649959411/5000000000000 : ℚ),(1299918823/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(32533691917/625000000000 : ℚ),(520539070673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35744276969/10000000000000 : ℚ),(3574427697/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(206834688747/2500000000000 : ℚ),(827338754989/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-1174363498221/80000000000000 : ℚ), (-7/4 : ℚ), (-15419835981/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-2099687372013/16000000000000 : ℚ), (11/4 : ℚ), (-666292129503/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4402830687131/470000000000000 : ℚ), (208646345655659/13290000000000000 : ℚ), (68053618757711/2000000000000000 : ℚ)]
          pairSlope := ![(-1885585159469/7343750000000 : ℚ), (1937905809203/20765625000000 : ℚ), (7074817244607/62500000000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-29/224 : ℚ), (-19/96 : ℚ)]
          pairUpper := ![(-13/352 : ℚ), (17/52 : ℚ), (89/224 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(550708427/5000000000000 : ℚ),(220283371/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(477201675457/10000000000000 : ℚ),(238600837729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15143002943/5000000000000 : ℚ),(30286005887/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(790024332909/10000000000000 : ℚ),(79002433291/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (1/4 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 1 (3/4 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (3/4 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-11069045648073/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (12500642278809/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(989541746707/41250000000000 : ℚ), (-536625115589131/2566250000000000 : ℚ), (-320454999521421/3320000000000000 : ℚ)]
          pairSlope := ![(-177934499051/1718750000000 : ℚ), (268473131875473/320781250000000 : ℚ), (32148362328577/51875000000000 : ℚ)]
          pairLower := ![(-17/48 : ℚ), (27/92 : ℚ), (119/704 : ℚ)]
          pairUpper := ![(31/192 : ℚ), (155/224 : ℚ), (41/64 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(162780083059/5000000000000 : ℚ),(325560166119/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1157466877667/10000000000000 : ℚ),(289366719417/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(606541815427/10000000000000 : ℚ),(151635453857/2500000000000 : ℚ)⟩, ⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(16464957413/2000000000000 : ℚ),(41162393533/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36369159137/5000000000000 : ℚ),(2909532731/400000000000 : ℚ)⟩, ⟨(3700206277113/10000000000000 : ℚ),(1850103138557/5000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-4277750311209/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (4779884284351/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4473402933847/198000000000000 : ℚ), (-2134167135485281/10265000000000000 : ℚ), (-315738860308937/3320000000000000 : ℚ)]
          pairSlope := ![(-127366467083/1289062500000 : ℚ), (66196727415049/80195312500000 : ℚ), (31497547481037/51875000000000 : ℚ)]
          pairLower := ![(-17/48 : ℚ), (27/92 : ℚ), (119/704 : ℚ)]
          pairUpper := ![(31/192 : ℚ), (155/224 : ℚ), (41/64 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38194199207/1250000000000 : ℚ),(305553593657/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135792167169/1250000000000 : ℚ),(1086337337353/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2249474973/39062500000 : ℚ),(575865593089/10000000000000 : ℚ)⟩, ⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(75323298697/10000000000000 : ℚ),(37661649349/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16599931189/2500000000000 : ℚ),(66399724757/10000000000000 : ℚ)⟩, ⟨(726540979721/2000000000000 : ℚ),(1816352449303/5000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-23085065320681/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (99287205483303/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2954110269047/150000000000000 : ℚ), (-15369416335569/50000000000000 : ℚ), (-272047065468403/1487500000000000 : ℚ)]
          pairSlope := ![(55975599653/1562500000000 : ℚ), (787841807011/781250000000 : ℚ), (36950797084839/46484375000000 : ℚ)]
          pairLower := ![(-19/96 : ℚ), (3/8 : ℚ), (373/1408 : ℚ)]
          pairUpper := ![(13/48 : ℚ), (41/56 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67897250943/1000000000000 : ℚ),(678972509431/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(919325976697/5000000000000 : ℚ),(367730390679/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(138470315663/5000000000000 : ℚ),(276940631327/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-9043735654083/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (38484853836231/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1031779818017/56250000000000 : ℚ), (-15366656121143/50000000000000 : ℚ), (-1080242245354217/5950000000000000 : ℚ)]
          pairSlope := ![(2486668501/73242187500 : ℚ), (6245360882481/6250000000000 : ℚ), (4550524603053/5810546875000 : ℚ)]
          pairLower := ![(-19/96 : ℚ), (3/8 : ℚ), (373/1408 : ℚ)]
          pairUpper := ![(13/48 : ℚ), (41/56 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(645981118147/10000000000000 : ℚ),(161495279537/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174931153801/1000000000000 : ℚ),(1749311538011/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(64786123629/2500000000000 : ℚ),(259144494517/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-8512070027023/200000000000000 : ℚ)]
        slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (52975777299327/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(4267437171679699/114150000000000000 : ℚ), (-6489724347193/110000000000000 : ℚ), (-185731897106963/1632500000000000 : ℚ)]
        pairSlope := ![(-12618253881641/111474609375000 : ℚ), (1378127392149/2750000000000 : ℚ), (3542390343381/5101562500000 : ℚ)]
        pairLower := ![(-203/512 : ℚ), (1/8 : ℚ), (227/1280 : ℚ)]
        pairUpper := ![(61/296 : ℚ), (7/12 : ℚ), (11/16 : ℚ)]
        anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250355000793/10000000000000 : ℚ),(125177500397/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19620658259/200000000000 : ℚ),(981032912951/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(46856829647/5000000000000 : ℚ),(18742731859/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(35143332649/2500000000000 : ℚ),(140573330597/10000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
      { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-3273617555919/80000000000000 : ℚ)]
        slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (20158113834001/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(1347362793924403/38050000000000000 : ℚ), (-288817396499/5000000000000 : ℚ), (-734440425266647/6530000000000000 : ℚ)]
        pairSlope := ![(-8085203221149/74316406250000 : ℚ), (610482309219/1250000000000 : ℚ), (348266736657/510156250000 : ℚ)]
        pairLower := ![(-203/512 : ℚ), (1/8 : ℚ), (227/1280 : ℚ)]
        pairUpper := ![(61/296 : ℚ), (7/12 : ℚ), (11/16 : ℚ)]
        anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(233829825421/10000000000000 : ℚ),(116914912711/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(183255580309/2000000000000 : ℚ),(458138950773/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(8594956653/1000000000000 : ℚ),(85949566531/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(64949355399/5000000000000 : ℚ),(129898710799/10000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 0 (1/8 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-1609633314533/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (18563550384537/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3239801637782637/133310000000000000 : ℚ), (545997156477/93500000000000 : ℚ), (1257877517635453/79890000000000000 : ℚ)]
          pairSlope := ![(-159900003983841/2082968750000000 : ℚ), (2179020579143/5843750000000 : ℚ), (9140486025803/31207031250000 : ℚ)]
          pairLower := ![(-389/1184 : ℚ), (-1/64 : ℚ), (-37/704 : ℚ)]
          pairUpper := ![(129/704 : ℚ), (91/160 : ℚ), (659/1280 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11835539077/2500000000000 : ℚ),(47342156309/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68753890313/2000000000000 : ℚ),(171884725783/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24761920873/500000000000 : ℚ),(495238417461/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(27446597/78125000000 : ℚ),(3513164417/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(102363714797/10000000000000 : ℚ),(51181857399/5000000000000 : ℚ)⟩, ⟨(2179153414617/10000000000000 : ℚ),(1089576707309/5000000000000 : ℚ)⟩, ⟨(832709857281/5000000000000 : ℚ),(1665419714563/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-600240241773/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (6849186623037/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1520289547695181/66655000000000000 : ℚ), (1326533621047/233750000000000 : ℚ), (25294828377289/1664375000000000 : ℚ)]
          pairSlope := ![(-152377905940623/2082968750000000 : ℚ), (2118418485781/5843750000000 : ℚ), (5896044957803/20804687500000 : ℚ)]
          pairLower := ![(-389/1184 : ℚ), (-1/64 : ℚ), (-37/704 : ℚ)]
          pairUpper := ![(129/704 : ℚ), (91/160 : ℚ), (659/1280 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21437151491/5000000000000 : ℚ),(42874302983/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(311326664683/10000000000000 : ℚ),(77831666171/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(468429483303/10000000000000 : ℚ),(58553685413/1250000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3032005107/10000000000000 : ℚ),(758001277/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(47018297007/5000000000000 : ℚ),(18807318803/2000000000000 : ℚ)⟩, ⟨(2118526381713/10000000000000 : ℚ),(1059263190857/5000000000000 : ℚ)⟩, ⟨(805522133163/5000000000000 : ℚ),(1611044266327/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-15987962219/8000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (7722163629963/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(76088583860639/4065625000000000 : ℚ), (9199621697109/410000000000000 : ℚ), (119818205264631/10690000000000000 : ℚ)]
          pairSlope := ![(-134514103058863/1016406250000000 : ℚ), (660614399033/5125000000000 : ℚ), (51509773203/167031250000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-11/80 : ℚ), (-23/640 : ℚ)]
          pairUpper := ![(83/704 : ℚ), (3/8 : ℚ), (25/48 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11755854571/10000000000000 : ℚ),(2938963643/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17875378773/1250000000000 : ℚ),(28600606037/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(9428601501/2000000000000 : ℚ),(23571503753/5000000000000 : ℚ)⟩, ⟨(629432599/5000000000000 : ℚ),(1258865199/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1945112331/625000000000 : ℚ),(31121797297/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(859125652649/5000000000000 : ℚ),(1718251305299/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-145253862219/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (2776600318701/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(287512195626163/16262500000000000 : ℚ), (173869136669/8200000000000 : ℚ), (57910379651887/5345000000000000 : ℚ)]
          pairSlope := ![(-128305846962029/1016406250000000 : ℚ), (631194689407/5125000000000 : ℚ), (4986139427637/16703125000000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-11/80 : ℚ), (-23/640 : ℚ)]
          pairUpper := ![(83/704 : ℚ), (3/8 : ℚ), (25/48 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10375275871/10000000000000 : ℚ),(324227371/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25241821079/2000000000000 : ℚ),(31552276349/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(10672653963/2500000000000 : ℚ),(42690615853/10000000000000 : ℚ)⟩, ⟨(532999283/5000000000000 : ℚ),(1065998567/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13983308711/5000000000000 : ℚ),(27966617423/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(332622494889/2000000000000 : ℚ),(831556237223/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/8 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-10394471545043/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (60077043850833/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(416019076843/23000000000000 : ℚ), (-88825797837403/565000000000000 : ℚ), (-39204737607719/482500000000000 : ℚ)]
            pairSlope := ![(18479384747/359375000000 : ℚ), (99061142808693/141250000000000 : ℚ), (8059145866563/15078125000000 : ℚ)]
            pairLower := ![(-415/2368 : ℚ), (41/156 : ℚ), (235/1408 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (5/8 : ℚ), (37/64 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(305719751323/10000000000000 : ℚ),(76429937831/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1112537849089/10000000000000 : ℚ),(111253784909/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90761000859/10000000000000 : ℚ),(4538050043/500000000000 : ℚ)⟩, ⟨(54213817971/2000000000000 : ℚ),(4235454529/156250000000 : ℚ)⟩, ⟨(39776454051/5000000000000 : ℚ),(79552908103/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-32099033459/640000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (4588998401823/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(182186531884729/10810000000000000 : ℚ), (-175714019153979/1130000000000000 : ℚ), (-461536895875841/5790000000000000 : ℚ)]
            pairSlope := ![(4112606452491/84453125000000 : ℚ), (48599023861947/70625000000000 : ℚ), (23575290810841/45234375000000 : ℚ)]
            pairLower := ![(-415/2368 : ℚ), (41/156 : ℚ), (235/1408 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (5/8 : ℚ), (37/64 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11463940521/400000000000 : ℚ),(143299256513/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130369272779/1250000000000 : ℚ),(1042954182233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41596098759/5000000000000 : ℚ),(83192197519/10000000000000 : ℚ)⟩, ⟨(6338740449/250000000000 : ℚ),(253549617961/10000000000000 : ℚ)⟩, ⟨(14548201787/2000000000000 : ℚ),(9092626117/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩] }
        )
        (.split 3 (3/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-325330260883/200000000000000 : ℚ), (-17/10 : ℚ), (-2195277704873/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (6783356750751/200000000000000 : ℚ), (27/10 : ℚ), (22568958259893/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(659955573582429/91720000000000000 : ℚ), (-251696592153/6250000000000 : ℚ), (-319839819343043/18890000000000000 : ℚ)]
              pairSlope := ![(-6478719565527/1433125000000000 : ℚ), (40723090587/97656250000 : ℚ), (4729164580393/18447265625000 : ℚ)]
              pairLower := ![(-865/5184 : ℚ), (13/128 : ℚ), (97/1408 : ℚ)]
              pairUpper := ![(109/704 : ℚ), (17/32 : ℚ), (207/512 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(9568537083/10000000000000 : ℚ),(2392134271/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32283495659/5000000000000 : ℚ),(64566991319/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(62808858803/5000000000000 : ℚ),(125617717607/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(417943671479/10000000000000 : ℚ),(10448591787/250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(19874125049/2500000000000 : ℚ),(79496500197/10000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1823881101/2500000000000 : ℚ),(1459104881/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(86714362993/1000000000000 : ℚ),(867143629931/10000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-117777765991/80000000000000 : ℚ), (-7/4 : ℚ), (-164669520489/16000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (2429759626349/80000000000000 : ℚ), (11/4 : ℚ), (8375004983697/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(48190582142591/7337600000000000 : ℚ), (-21568598949999/550000000000000 : ℚ), (-61404955094343/3778000000000000 : ℚ)]
              pairSlope := ![(-12045388772241/2866250000000000 : ℚ), (434408753507/1074218750000 : ℚ), (9046099491033/36894531250000 : ℚ)]
              pairLower := ![(-865/5184 : ℚ), (13/128 : ℚ), (97/1408 : ℚ)]
              pairUpper := ![(109/704 : ℚ), (17/32 : ℚ), (207/512 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8412697569/10000000000000 : ℚ),(841269757/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5881054303/1000000000000 : ℚ),(58810543031/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(110443619379/10000000000000 : ℚ),(5522180969/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380682044713/10000000000000 : ℚ),(190341022357/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(18172119071/2500000000000 : ℚ),(14537695257/2000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(159553001/250000000000 : ℚ),(6382120041/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(828754801043/10000000000000 : ℚ),(207188700261/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-7552783876969/200000000000000 : ℚ), (-17/10 : ℚ), (-9825600171723/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (9826793817849/40000000000000 : ℚ), (27/10 : ℚ), (57985353840087/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(432781446868611/122150000000000000 : ℚ), (-251696592153/6250000000000 : ℚ), (-27971932565887/281000000000000 : ℚ)]
              pairSlope := ![(52262610388659/477148437500000 : ℚ), (40723090587/97656250000 : ℚ), (358719152693/686035156250 : ℚ)]
              pairLower := ![(-109/3456 : ℚ), (13/128 : ℚ), (631/2816 : ℚ)]
              pairUpper := ![(51/176 : ℚ), (17/32 : ℚ), (67/128 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(111070351131/5000000000000 : ℚ),(222140702263/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288988240343/10000000000000 : ℚ),(36123530043/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(909888316467/10000000000000 : ℚ),(227472079117/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107380284889/1000000000000 : ℚ),(1073802848891/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(442458423/5000000000000 : ℚ),(884916847/10000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(176226458537/10000000000000 : ℚ),(88113229269/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(17641084357/500000000000 : ℚ),(352821687141/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-2898265577463/80000000000000 : ℚ), (-7/4 : ℚ), (-3788837570193/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (18654893408239/80000000000000 : ℚ), (11/4 : ℚ), (22123050648303/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(202914691279763/61075000000000000 : ℚ), (-21568598949999/550000000000000 : ℚ), (-822877140026129/8430000000000000 : ℚ)]
              pairSlope := ![(49136993523189/477148437500000 : ℚ), (434408753507/1074218750000 : ℚ), (16748081739829/32929687500000 : ℚ)]
              pairLower := ![(-109/3456 : ℚ), (13/128 : ℚ), (631/2816 : ℚ)]
              pairUpper := ![(51/176 : ℚ), (17/32 : ℚ), (67/128 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(207018969817/10000000000000 : ℚ),(103509484909/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67657813753/2500000000000 : ℚ),(270631255013/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(423974850187/5000000000000 : ℚ),(6783597603/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502796605643/5000000000000 : ℚ),(1005593211287/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(744466399/10000000000000 : ℚ),(930583/12500000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(163527557159/10000000000000 : ℚ),(4088188929/250000000000 : ℚ)⟩]
              upperPowers := ![⟨(331633311673/10000000000000 : ℚ),(165816655837/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩] }
          )
        )
      )
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-5834761742313/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (41764807537659/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(842910109623977/53090000000000000 : ℚ), (-24625350697269/610000000000000 : ℚ), (-5529792905470711/62270000000000000 : ℚ)]
            pairSlope := ![(6215463818901/1327250000000000 : ℚ), (26848593372421/76250000000000 : ℚ), (6716320762119/12162109375000 : ℚ)]
            pairLower := ![(-4/19 : ℚ), (1/8 : ℚ), (911/5120 : ℚ)]
            pairUpper := ![(143/648 : ℚ), (21/46 : ℚ), (7/12 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85805319739/5000000000000 : ℚ),(171610639479/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48338897613/625000000000 : ℚ),(773422361809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(94552000773/10000000000000 : ℚ),(47276000387/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(169104352287/10000000000000 : ℚ),(5284511009/312500000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-2228325445567/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (15781409154907/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4879313548497/331812500000000 : ℚ), (-23863187489651/610000000000000 : ℚ), (-678786249188049/7783750000000000 : ℚ)]
            pairSlope := ![(2931568845489/663625000000000 : ℚ), (6466721494783/19062500000000 : ℚ), (3276824841831/6081054687500 : ℚ)]
            pairLower := ![(-4/19 : ℚ), (1/8 : ℚ), (911/5120 : ℚ)]
            pairUpper := ![(143/648 : ℚ), (21/46 : ℚ), (7/12 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159166103253/10000000000000 : ℚ),(79583051627/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89667097471/1250000000000 : ℚ),(717336779769/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(86732755469/10000000000000 : ℚ),(8673275547/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(156798836909/10000000000000 : ℚ),(15679883691/1000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-2721963923633/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (1033652217123/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(126016698054733/7825625000000000 : ℚ), (24557232540159/22790000000000000 : ℚ), (-7732799963409/238750000000000 : ℚ)]
            pairSlope := ![(14565812305693/978203125000000 : ℚ), (3066465978693/17804687500000 : ℚ), (75013441467/186523437500 : ℚ)]
            pairLower := ![(-527/2624 : ℚ), (-1/160 : ℚ), (107/1280 : ℚ)]
            pairUpper := ![(41/176 : ℚ), (14/39 : ℚ), (17/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40028881229/5000000000000 : ℚ),(80057762459/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59817836639/1250000000000 : ℚ),(478542693113/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26225049333/2000000000000 : ℚ),(65562623333/5000000000000 : ℚ)⟩, ⟨(699449/625000000000 : ℚ),(2238237/2000000000000 : ℚ)⟩, ⟨(12298985279/10000000000000 : ℚ),(38434329/31250000000 : ℚ)⟩]
            upperPowers := ![⟨(195718649351/10000000000000 : ℚ),(24464831169/1250000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-1024956942377/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (385103529899/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(467138852456137/31302500000000000 : ℚ), (23326592665413/22790000000000000 : ℚ), (-180525267268877/5730000000000000 : ℚ)]
            pairSlope := ![(27491269806693/1956406250000000 : ℚ), (11653402048509/71218750000000 : ℚ), (1745328694867/4476562500000 : ℚ)]
            pairLower := ![(-527/2624 : ℚ), (-1/160 : ℚ), (107/1280 : ℚ)]
            pairUpper := ![(41/176 : ℚ), (14/39 : ℚ), (17/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9151401271/1250000000000 : ℚ),(73211210169/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109404411903/2500000000000 : ℚ),(437617647613/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15126507617/1250000000000 : ℚ),(121012060937/10000000000000 : ℚ)⟩, ⟨(2170751/2500000000000 : ℚ),(1736601/2000000000000 : ℚ)⟩, ⟨(10863705203/10000000000000 : ℚ),(2715926301/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(181968313279/10000000000000 : ℚ),(568650979/31250000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 1 cell1100Proof cell1101Proof

private def cell111Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (3/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-3577545156301/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (49110370011/320000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(452996071966133/14950000000000000 : ℚ), (9449184479499/4285000000000000 : ℚ), (-1942040717913/16000000000000 : ℚ)]
          pairSlope := ![(-160657233022453/934375000000000 : ℚ), (17105936287913/66953125000000 : ℚ), (3527185055543/5000000000000 : ℚ)]
          pairLower := ![(-59/136 : ℚ), (-1/116 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(11/76 : ℚ), (29/64 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2630547909/250000000000 : ℚ),(105221916361/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71050882539/1250000000000 : ℚ),(568407060313/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(26666341/10000000000000 : ℚ),(13333171/5000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-1353962325139/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (2298711547077/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21568060549077/747500000000000 : ℚ), (4540279670673/2142500000000000 : ℚ), (-9603940649699/80000000000000 : ℚ)]
          pairSlope := ![(-7726744868051/46718750000000 : ℚ), (16442184437669/66953125000000 : ℚ), (3468443283137/5000000000000 : ℚ)]
          pairLower := ![(-59/136 : ℚ), (-1/116 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(11/76 : ℚ), (29/64 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96711594651/10000000000000 : ℚ),(24177898663/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522434442517/10000000000000 : ℚ),(261217221259/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(21025219/10000000000000 : ℚ),(1051261/500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-198057509667/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (13671961517403/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(876626463944717/41450000000000000 : ℚ), (159128876188767/9910000000000000 : ℚ), (-6538850736993/49900000000000 : ℚ)]
          pairSlope := ![(-148173292877103/647656250000000 : ℚ), (8585750143751/77421875000000 : ℚ), (438263666732/609130859375 : ℚ)]
          pairLower := ![(-269/576 : ℚ), (-15/128 : ℚ), (205/1024 : ℚ)]
          pairUpper := ![(9/104 : ℚ), (23/68 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29126104361/10000000000000 : ℚ),(14563052181/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7912014767/312500000000 : ℚ),(50636894509/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1279942473111/10000000000000 : ℚ),(159992809139/1250000000000 : ℚ)⟩, ⟨(30618187721/10000000000000 : ℚ),(15309093861/5000000000000 : ℚ)⟩, ⟨(129994668819/10000000000000 : ℚ),(6499733441/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3376018113/2500000000000 : ℚ),(13504072453/10000000000000 : ℚ)⟩, ⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-365976082203/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (4999217305027/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(210051508493087/10362500000000000 : ℚ), (9351981508573/619375000000000 : ℚ), (-129424412622901/998000000000000 : ℚ)]
          pairSlope := ![(-142761333067587/647656250000000 : ℚ), (8158233497683/77421875000000 : ℚ), (862166872419/1218261718750 : ℚ)]
          pairLower := ![(-269/576 : ℚ), (-15/128 : ℚ), (205/1024 : ℚ)]
          pairUpper := ![(9/104 : ℚ), (23/68 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26141148727/10000000000000 : ℚ),(3267643591/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56809287557/2500000000000 : ℚ),(227237150229/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(616065579693/5000000000000 : ℚ),(1232131159387/10000000000000 : ℚ)⟩, ⟨(6876438363/2500000000000 : ℚ),(27505753453/10000000000000 : ℚ)⟩, ⟨(3748420107/312500000000 : ℚ),(4797977737/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(477953019/400000000000 : ℚ),(2987206369/2500000000000 : ℚ)⟩, ⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-3118303/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (-4695741909/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(419574876214331/34830000000000000 : ℚ), (58401706570411/2440000000000000 : ℚ), (13156835198187/2480000000000000 : ℚ)]
          pairSlope := ![(-756879015211/3401367187500 : ℚ), (-3988203585821/152500000000000 : ℚ), (13123892000387/38750000000000 : ℚ)]
          pairLower := ![(-283/640 : ℚ), (-31/112 : ℚ), (-1/64 : ℚ)]
          pairUpper := ![(37/704 : ℚ), (47/208 : ℚ), (241/448 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91713/10000000000000 : ℚ),(45857/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86958183/10000000000000 : ℚ),(10869773/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(69026755977/625000000000 : ℚ),(1104428095633/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(27446597/78125000000 : ℚ),(3513164417/10000000000000 : ℚ)⟩, ⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(374994909963/2000000000000 : ℚ),(234371818727/1250000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-911439/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (-1357967347/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(22318872359723/1935000000000000 : ℚ), (409046620627/18300000000000 : ℚ), (2550039891563/496000000000000 : ℚ)]
          pairSlope := ![(-258436727659/1209375000000 : ℚ), (-14219486281/571875000000 : ℚ), (12723441266431/38750000000000 : ℚ)]
          pairLower := ![(-283/640 : ℚ), (-31/112 : ℚ), (-1/64 : ℚ)]
          pairUpper := ![(37/704 : ℚ), (47/208 : ℚ), (241/448 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65101/10000000000000 : ℚ),(32551/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15431447/2500000000000 : ℚ),(61725789/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16566768183/156250000000 : ℚ),(1060273163713/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3032005107/10000000000000 : ℚ),(758001277/2500000000000 : ℚ)⟩, ⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(363548472513/2000000000000 : ℚ),(908871181283/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (3/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-1880436458773/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (20472977409039/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(112586858105761/7690000000000000 : ℚ), (1727470133043/168500000000000 : ℚ), (-29685163600757/625000000000000 : ℚ)]
            pairSlope := ![(-3711445955789/120156250000000 : ℚ), (6219333952481/52656250000000 : ℚ), (2383501020539/4882812500000 : ℚ)]
            pairLower := ![(-203/832 : ℚ), (-5/64 : ℚ), (13/128 : ℚ)]
            pairUpper := ![(31/176 : ℚ), (17/52 : ℚ), (151/256 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13826738667/2500000000000 : ℚ),(55306954669/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189564605639/5000000000000 : ℚ),(379129211279/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(221771799979/10000000000000 : ℚ),(11088589999/500000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-703246219967/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (7575469484891/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8148493289957/600781250000000 : ℚ), (6497802606543/674000000000000 : ℚ), (-58081396071561/1250000000000000 : ℚ)]
            pairSlope := ![(-17491598435597/600781250000000 : ℚ), (2944951067669/26328125000000 : ℚ), (580779512759/1220703125000 : ℚ)]
            pairLower := ![(-203/832 : ℚ), (-5/64 : ℚ), (13/128 : ℚ)]
            pairUpper := ![(31/176 : ℚ), (17/52 : ℚ), (151/256 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50231872853/10000000000000 : ℚ),(25115936427/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8608488051/250000000000 : ℚ),(344339522041/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(103334409319/5000000000000 : ℚ),(206668818639/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-627756693569/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (10260843667029/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(643419301330629/55630000000000000 : ℚ), (51663950381593/5742500000000000 : ℚ), (-172275761778237/2832500000000000 : ℚ)]
            pairSlope := ![(-760504227681/10865234375000 : ℚ), (27666428948193/717812500000000 : ℚ), (718043085382/1383056640625 : ℚ)]
            pairLower := ![(-353/1280 : ℚ), (-29/224 : ℚ), (127/1024 : ℚ)]
            pairUpper := ![(21/176 : ℚ), (13/58 : ℚ), (67/112 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9231716081/5000000000000 : ℚ),(18463432163/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190015623463/10000000000000 : ℚ),(23751952933/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(154345791013/5000000000000 : ℚ),(308691582027/10000000000000 : ℚ)⟩, ⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(35682901707/10000000000000 : ℚ),(8920725427/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(16072295071/5000000000000 : ℚ),(32144590143/10000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(2497544908731/10000000000000 : ℚ),(624386227183/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-230047028033/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (3720387255629/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(299241719700783/27815000000000000 : ℚ), (2973458004519/358906250000000 : ℚ), (-506539629786943/8497500000000000 : ℚ)]
            pairSlope := ![(-2865866266659/43460937500000 : ℚ), (25877452837187/717812500000000 : ℚ), (4203592302007/8298339843750 : ℚ)]
            pairLower := ![(-353/1280 : ℚ), (-29/224 : ℚ), (127/1024 : ℚ)]
            pairUpper := ![(21/176 : ℚ), (13/58 : ℚ), (67/112 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4107982643/2500000000000 : ℚ),(16431930573/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169108511619/10000000000000 : ℚ),(8455425581/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28943631701/1000000000000 : ℚ),(289436317011/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(6429324523/2000000000000 : ℚ),(4018327827/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(28903020041/10000000000000 : ℚ),(14451510021/5000000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(2434199366619/10000000000000 : ℚ),(121709968331/500000000000 : ℚ)⟩] }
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
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,0] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/2,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart001
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1/2,1/2,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,0] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart000.checkedPacket, HlawkaHalfFarEta12CoverPart001.checkedPacket⟩

#print axioms solution
