-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_005
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:52:10.894039+00:00
-- url     : https://prove2.me/submissions/b0c0c776-8965-44f2-982f-c1930dd87494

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
namespace HlawkaHalfEta19FacesSecondPart002
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-2750219423977/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (71652368464821/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(878759059689/100000000000000 : ℚ), (-13076652717373/168250000000000 : ℚ), (-3791757238480153/6935000000000000 : ℚ)]
          pairSlope := ![(-1489548075491/25000000000000 : ℚ), (23219012869551/52578125000000 : ℚ), (48111491363481/34675000000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (271/1296 : ℚ), (20/39 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (15/32 : ℚ), (93/112 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50555504117/1250000000000 : ℚ),(404444032937/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1326895712311/10000000000000 : ℚ),(165861964039/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(3026811004293/5000000000000 : ℚ),(6053622008587/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-5335652659229/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (27508097413731/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(406699443279/50000000000000 : ℚ), (-510386926404119/6730000000000000 : ℚ), (-382716493678831/693500000000000 : ℚ)]
          pairSlope := ![(-349077451163/6250000000000 : ℚ), (44937199887201/105156250000000 : ℚ), (300567602360571/216718750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (271/1296 : ℚ), (20/39 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (15/32 : ℚ), (93/112 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190559023543/5000000000000 : ℚ),(381118047087/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62518403213/500000000000 : ℚ),(1250368064261/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩]
          upperPowers := ![⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(5997614477607/10000000000000 : ℚ),(749701809701/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-32163338303349/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (122342922274419/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5101813394397/890000000000000 : ℚ), (-1079504630427449/6085000000000000 : ℚ), (-49631383171218853/72770000000000000 : ℚ)]
          pairSlope := ![(2301311595627/27812500000000 : ℚ), (131474596370427/190156250000000 : ℚ), (712723543048881/454812500000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (1699/5184 : ℚ), (457/780 : ℚ)]
          pairUpper := ![(9/34 : ℚ), (9/16 : ℚ), (117/136 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236495134583/2500000000000 : ℚ),(945980538333/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(566402417937/2500000000000 : ℚ),(2265609671749/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(1180560687711/5000000000000 : ℚ),(2361121375423/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(69087854837/2500000000000 : ℚ),(276351419349/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(666111258537/1000000000000 : ℚ),(6661112585371/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-12677834936253/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (47713648450941/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4747472582973/890000000000000 : ℚ), (-1067462934034081/6085000000000000 : ℚ), (-785569299693937/1137031250000000 : ℚ)]
          pairSlope := ![(269556391899/3476562500000 : ℚ), (128777931742851/190156250000000 : ℚ), (285908056156749/181925000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (1699/5184 : ℚ), (457/780 : ℚ)]
          pairUpper := ![(9/34 : ℚ), (9/16 : ℚ), (117/136 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452779819151/5000000000000 : ℚ),(905559638303/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(433760440463/2000000000000 : ℚ),(542200550579/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(459768685487/2000000000000 : ℚ),(574710856859/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(64645736513/2500000000000 : ℚ),(258582946053/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1322236426533/2000000000000 : ℚ),(3305591066333/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 0 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-5131822527963/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (38521899113211/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(9921718444913/1489000000000000 : ℚ), (-129128225422261/5225000000000000 : ℚ), (-804782095433494537/1843190000000000000 : ℚ)]
            pairSlope := ![(-63355936994793/930625000000000 : ℚ), (36821909726343/163281250000000 : ℚ), (56434893392058831/46079750000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (109/864 : ℚ), (157/347 : ℚ)]
            pairUpper := ![(365/4496 : ℚ), (1699/5184 : ℚ), (1237/1560 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150935956703/10000000000000 : ℚ),(4716748647/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44585531381/625000000000 : ℚ),(713368502097/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(36718886373/312500000000 : ℚ),(1175004363937/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2841186391/2500000000000 : ℚ),(2272949113/2000000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(5345173091643/10000000000000 : ℚ),(1336293272911/2500000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-1955215748511/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (14521468918407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(91921135354357/14890000000000000 : ℚ), (-24704468132609/1045000000000000 : ℚ), (-80929245401549983/184319000000000000 : ℚ)]
            pairSlope := ![(-59276122191703/930625000000000 : ℚ), (6991550082963/32656250000000 : ℚ), (56218865267435793/46079750000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (109/864 : ℚ), (157/347 : ℚ)]
            pairUpper := ![(365/4496 : ℚ), (1699/5184 : ℚ), (1237/1560 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139658267749/10000000000000 : ℚ),(558633071/40000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(330033384509/5000000000000 : ℚ),(660066769019/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(1129322519709/10000000000000 : ℚ),(112932251971/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10023815057/10000000000000 : ℚ),(5011907529/5000000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(528352818493/1000000000000 : ℚ),(5283528184931/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-2006731037019/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (21328276853493/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(90916793259943/15535000000000000 : ℚ), (-7790890512841/1585000000000000 : ℚ), (-9050368230539/27500000000000 : ℚ)]
            pairSlope := ![(-27699972019027/388375000000000 : ℚ), (20551380642027/173359375000000 : ℚ), (8797360878817/8250000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/162 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(687/9680 : ℚ), (889/3456 : ℚ), (1065/1388 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59021501087/10000000000000 : ℚ),(1844421909/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(394968089879/10000000000000 : ℚ),(9874202247/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(790532493/1000000000000 : ℚ),(7905324931/10000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(4890940533353/10000000000000 : ℚ),(2445470266677/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-751381846793/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (7901455572703/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(168567571601527/31070000000000000 : ℚ), (-7310981613803/1585000000000000 : ℚ), (-1196368089187493/3630000000000000 : ℚ)]
            pairSlope := ![(-25899445937871/388375000000000 : ℚ), (19215855640323/173359375000000 : ℚ), (1440988454996873/1361250000000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/162 : ℚ), (3/8 : ℚ)]
            pairUpper := ![(687/9680 : ℚ), (889/3456 : ℚ), (1065/1388 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6708766489/1250000000000 : ℚ),(53670131913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179578535743/5000000000000 : ℚ),(359157071487/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(6925861369/10000000000000 : ℚ),(692586137/1000000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(2413294893259/5000000000000 : ℚ),(4826589786519/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-18387256611319/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (86035355515089/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(772702782787/156250000000000 : ℚ), (-1837600681746071/19610000000000000 : ℚ), (-459544665792180681/798190000000000000 : ℚ)]
            pairSlope := ![(5480512426421/78125000000000 : ℚ), (1110070960722/2393798828125 : ℚ), (14186070463903923/9977375000000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (889/3456 : ℚ), (371/694 : ℚ)]
            pairUpper := ![(547/2248 : ℚ), (1157/2592 : ℚ), (647/780 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(540801665037/10000000000000 : ℚ),(270400832519/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1593247324353/10000000000000 : ℚ),(796623662177/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(92174117887/500000000000 : ℚ),(1843482357741/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(220148511037/10000000000000 : ℚ),(110074255519/5000000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(754564108133/1250000000000 : ℚ),(1207302573013/2000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-7173048988137/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (33208068770239/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(62982812362003/13750000000000000 : ℚ), (-448967831490583/4902500000000000 : ℚ), (-46417765491816027/79819000000000000 : ℚ)]
            pairSlope := ![(7033618146641/107421875000000 : ℚ), (68777255809899/153203125000000 : ℚ), (56753331981795423/39909500000000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (889/3456 : ℚ), (371/694 : ℚ)]
            pairUpper := ![(547/2248 : ℚ), (1157/2592 : ℚ), (647/780 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64045080251/1250000000000 : ℚ),(512360642009/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(754728835687/5000000000000 : ℚ),(12075661371/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(1786650921479/10000000000000 : ℚ),(44666273037/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(51282042247/2500000000000 : ℚ),(205128168989/10000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(598035017381/1000000000000 : ℚ),(5980350173811/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-11728523890673/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (64822671532557/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(133877460136603/28790000000000000 : ℚ), (-24360748218743/475000000000000 : ℚ), (-1180073852117149/2514000000000000 : ℚ)]
            pairSlope := ![(11772949839673/179937500000000 : ℚ), (27132343654491/81640625000000 : ℚ), (1505091341565001/1178437500000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (121/648 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(1137/4840 : ℚ), (671/1728 : ℚ), (561/694 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172478292509/5000000000000 : ℚ),(344956585019/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240083968639/2000000000000 : ℚ),(300104960799/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(6256346591/312500000000 : ℚ),(200203090913/10000000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(2815134566931/5000000000000 : ℚ),(5630269133863/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-4537472847079/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (24812893432063/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(61882038121917/14395000000000000 : ℚ), (-124069852167/2500000000000 : ℚ), (-5940807796234261/12570000000000000 : ℚ)]
            pairSlope := ![(21941291810691/359875000000000 : ℚ), (68496025869/214843750000 : ℚ), (375274077869393/294609375000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (121/648 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(1137/4840 : ℚ), (671/1728 : ℚ), (561/694 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324105203361/10000000000000 : ℚ),(162052601681/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(563929396183/5000000000000 : ℚ),(1127858792367/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(186215802671/10000000000000 : ℚ),(11638487667/625000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(2785347138041/5000000000000 : ℚ),(5570694276083/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-26234120122873/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (107611830157779/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(363882865152503/85895000000000000 : ℚ), (-13076652717373/168250000000000 : ℚ), (-14391992546705863/13870000000000000 : ℚ)]
          pairSlope := ![(41221434652223/1073687500000000 : ℚ), (23219012869551/52578125000000 : ℚ), (54015182201799/27089843750000 : ℚ)]
          pairLower := ![(-91/1124 : ℚ), (271/1296 : ℚ), (59/78 : ℚ)]
          pairUpper := ![(43/224 : ℚ), (15/32 : ℚ), (205/224 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385795884159/5000000000000 : ℚ),(771591768319/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498202917397/2500000000000 : ℚ),(1992811669589/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11280873233/10000000000000 : ℚ),(5640436617/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(2352962515061/5000000000000 : ℚ),(4705925030123/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(58031685539/5000000000000 : ℚ),(116063371079/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-10301766165611/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (8362093140291/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(66481742525097/17179000000000000 : ℚ), (-510386926404119/6730000000000000 : ℚ), (-734175278294967/693500000000000 : ℚ)]
          pairSlope := ![(190644831715177/5368437500000000 : ℚ), (44937199887201/105156250000000 : ℚ), (872548457684631/433437500000000 : ℚ)]
          pairLower := ![(-91/1124 : ℚ), (271/1296 : ℚ), (59/78 : ℚ)]
          pairUpper := ![(43/224 : ℚ), (15/32 : ℚ), (205/224 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(735840440399/10000000000000 : ℚ),(1839601101/25000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(950237856851/5000000000000 : ℚ),(1900475713703/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1989694817/2000000000000 : ℚ),(4974237043/5000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(4640693379627/10000000000000 : ℚ),(1160173344907/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(26717524179/2500000000000 : ℚ),(106870096717/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩] }
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-45087800368149/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (6053467349637/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-48656448603557/16290000000000000 : ℚ), (-108165424989427/916000000000000 : ℚ), (-345500241078537/237500000000000 : ℚ)]
            pairSlope := ![(125655759798737/1018125000000000 : ℚ), (15105910866021/28625000000000 : ℚ), (583000241078537/237500000000000 : ℚ)]
            pairLower := ![(17/692 : ℚ), (757/2592 : ℚ), (771/866 : ℚ)]
            pairUpper := ![(31/112 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331527943883/2500000000000 : ℚ),(1326111775533/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2802531180387/10000000000000 : ℚ),(700632795097/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(225369757/5000000000000 : ℚ),(90147903/2000000000000 : ℚ)⟩, ⟨(180183237737/5000000000000 : ℚ),(14414659019/400000000000 : ℚ)⟩, ⟨(7307158239821/10000000000000 : ℚ),(3653579119911/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-17883793688009/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (59391544292817/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-22857939029621/8145000000000000 : ℚ), (-530577438370999/4580000000000000 : ℚ), (-354664737749293/237500000000000 : ℚ)]
            pairSlope := ![(58929302735387/509062500000000 : ℚ), (73378754847027/143125000000000 : ℚ), (592164737749293/237500000000000 : ℚ)]
            pairLower := ![(17/692 : ℚ), (757/2592 : ℚ), (771/866 : ℚ)]
            pairUpper := ![(31/112 : ℚ), (15/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159676729357/1250000000000 : ℚ),(1277413834857/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2699615649673/10000000000000 : ℚ),(1349807824837/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(374492197/10000000000000 : ℚ),(187246099/5000000000000 : ℚ)⟩, ⟨(338857752739/10000000000000 : ℚ),(16942887637/500000000000 : ℚ)⟩, ⟨(7264828001157/10000000000000 : ℚ),(3632414000579/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-30828481511667/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (119120911329087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-193721386995429/571961000000000000 : ℚ), (-75077184469957/1225625000000000 : ℚ), (-67853718873887/47500000000000 : ℚ)]
            pairSlope := ![(265991335074207/2792778320312500 : ℚ), (27796245732603/76601562500000 : ℚ), (115353718873887/47500000000000 : ℚ)]
            pairLower := ![(1/281 : ℚ), (271/1296 : ℚ), (137/156 : ℚ)]
            pairUpper := ![(2065/8304 : ℚ), (4129/10368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(906720044459/10000000000000 : ℚ),(45336002223/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220594280239/1000000000000 : ℚ),(2205942802391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(489241/2000000000000 : ℚ),(1223103/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(3521106168283/5000000000000 : ℚ),(7042212336567/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(233457769469/10000000000000 : ℚ),(23345776947/1000000000000 : ℚ)⟩, ⟨(832539244821/10000000000000 : ℚ),(416269622411/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-12142139013211/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (46420613598271/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1807257680864859/5719610000000000000 : ℚ), (-1165465849275483/19610000000000000 : ℚ), (-17407856509127/11875000000000 : ℚ)]
            pairSlope := ![(1587924939349569/17873781250000000 : ℚ), (53449851656691/153203125000000 : ℚ), (29282856509127/11875000000000 : ℚ)]
            pairLower := ![(1/281 : ℚ), (271/1296 : ℚ), (137/156 : ℚ)]
            pairUpper := ![(2065/8304 : ℚ), (4129/10368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(867295643799/10000000000000 : ℚ),(4336478219/50000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211002789083/1000000000000 : ℚ),(2110027890831/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(92263/500000000000 : ℚ),(1845261/10000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(6996630101627/10000000000000 : ℚ),(1749157525407/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5444148667/250000000000 : ℚ),(217765946681/10000000000000 : ℚ)⟩, ⟨(31803301087/400000000000 : ℚ),(99385315897/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-63002883167367/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (186822966746439/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1308136094124739/54936250000000000 : ℚ), (-1938938678292917/8515000000000000 : ℚ), (-1042405204320983/807500000000000 : ℚ)]
          pairSlope := ![(7511593988549679/27468125000000000 : ℚ), (1038873884553/1330468750000 : ℚ), (1849905204320983/807500000000000 : ℚ)]
          pairLower := ![(773/8304 : ℚ), (4129/10368 : ℚ), (1409/1732 : ℚ)]
          pairUpper := ![(55/136 : ℚ), (9/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1853025975509/10000000000000 : ℚ),(185302597551/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1729842284689/5000000000000 : ℚ),(3459684569379/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2055506371/1250000000000 : ℚ),(16444050969/10000000000000 : ℚ)⟩, ⟨(832539244821/10000000000000 : ℚ),(416269622411/5000000000000 : ℚ)⟩, ⟨(715962700831/1250000000000 : ℚ),(5727701606649/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-25145008864763/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (14754735589649/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-10065472675631263/439490000000000000 : ℚ), (-1924332274637653/8515000000000000 : ℚ), (-533933873824883/403750000000000 : ℚ)]
          pairSlope := ![(898621700318631/3433515625000000 : ℚ), (51031472213313/66523437500000 : ℚ), (937683873824883/403750000000000 : ℚ)]
          pairLower := ![(773/8304 : ℚ), (4129/10368 : ℚ), (1409/1732 : ℚ)]
          pairUpper := ![(55/136 : ℚ), (9/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1796072061767/10000000000000 : ℚ),(224509007721/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3353348997647/10000000000000 : ℚ),(209584312353/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3650845299/2500000000000 : ℚ),(14603381197/10000000000000 : ℚ)⟩, ⟨(31803301087/400000000000 : ℚ),(99385315897/1250000000000 : ℚ)⟩, ⟨(5668896656697/10000000000000 : ℚ),(2834448328349/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-47800745223377/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (157007881779687/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2601890313287809/140042200000000000 : ℚ), (-695646411310607/4580000000000000 : ℚ), (-25197062356471/20187500000000 : ℚ)]
          pairSlope := ![(106281310086187701/437631875000000000 : ℚ), (43906979985543/71562500000000 : ℚ), (45384562356471/20187500000000 : ℚ)]
          pairLower := ![(365/4496 : ℚ), (1699/5184 : ℚ), (1237/1560 : ℚ)]
          pairUpper := ![(1583/4152 : ℚ), (2615/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(702952135637/5000000000000 : ℚ),(56236170851/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(290755336629/1000000000000 : ℚ),(2907553366291/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2841186391/2500000000000 : ℚ),(2272949113/2000000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(5345173091643/10000000000000 : ℚ),(1336293272911/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(740122554423/10000000000000 : ℚ),(92515319303/1250000000000 : ℚ)⟩, ⟨(78803969683/500000000000 : ℚ),(1576079393661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-18980392489643/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (61683893445207/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7793004335091957/437631875000000000 : ℚ), (-274202376971401/1832000000000000 : ℚ), (-103192400787691/80750000000000 : ℚ)]
          pairSlope := ![(10139623625890587/43763187500000000 : ℚ), (85681564142499/143125000000000 : ℚ), (183942400787691/80750000000000 : ℚ)]
          pairLower := ![(365/4496 : ℚ), (1699/5184 : ℚ), (1237/1560 : ℚ)]
          pairUpper := ![(1583/4152 : ℚ), (2615/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1355742320687/10000000000000 : ℚ),(84733895043/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1401906669209/5000000000000 : ℚ),(2803813338419/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10023815057/10000000000000 : ℚ),(5011907529/5000000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(528352818493/1000000000000 : ℚ),(5283528184931/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(705285276387/10000000000000 : ℚ),(176321319097/2500000000000 : ℚ)⟩, ⟨(1523064957129/10000000000000 : ℚ),(152306495713/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-1/16 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (3/4 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-12470287981239/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (67374558286983/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(568434149607479/167285000000000000 : ℚ), (-129128225422261/5225000000000000 : ℚ), (-1761594493480585479/1843190000000000000 : ℚ)]
        pairSlope := ![(1582390853672651/83642500000000000 : ℚ), (36821909726343/163281250000000 : ℚ), (10924078897598763/5759968750000000 : ℚ)]
        pairLower := ![(-45/484 : ℚ), (109/864 : ℚ), (252/347 : ℚ)]
        pairUpper := ![(43/281 : ℚ), (1699/5184 : ℚ), (2797/3120 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366773175917/10000000000000 : ℚ),(183386587959/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623838502657/5000000000000 : ℚ),(249535401063/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(8195233179/5000000000000 : ℚ),(16390466359/10000000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(2107957655299/5000000000000 : ℚ),(4215915310599/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(62930005009/10000000000000 : ℚ),(6293000501/1000000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(3722393315921/5000000000000 : ℚ),(7444786631843/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-4829924825457/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (25819012136709/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(513688689952237/167285000000000000 : ℚ), (-24704468132609/1045000000000000 : ℚ), (-1794623911429974367/1843190000000000000 : ℚ)]
        pairSlope := ![(1453112109756483/83642500000000000 : ℚ), (6991550082963/32656250000000 : ℚ), (44052595958605377/23039875000000000 : ℚ)]
        pairLower := ![(-45/484 : ℚ), (109/864 : ℚ), (252/347 : ℚ)]
        pairUpper := ![(43/281 : ℚ), (1699/5184 : ℚ), (2797/3120 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86248657597/2500000000000 : ℚ),(344994630389/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1173591460759/10000000000000 : ℚ),(29339786519/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(7277457413/5000000000000 : ℚ),(14554914827/10000000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(2074509537423/5000000000000 : ℚ),(4149019074847/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(57292249309/10000000000000 : ℚ),(5729224931/1000000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(1480843436023/2000000000000 : ℚ),(1851054295029/2500000000000 : ℚ)⟩] }
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-5568953683287/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (40556529652653/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(180020964480859/81440000000000000 : ℚ), (-7790890512841/1585000000000000 : ℚ), (-6076928116060403/7660000000000000 : ℚ)]
          pairSlope := ![(2657595261321/10180000000000000 : ℚ), (20551380642027/173359375000000 : ℚ), (805653071100929/478750000000000 : ℚ)]
          pairLower := ![(-67/648 : ℚ), (7/162 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(101/968 : ℚ), (889/3456 : ℚ), (4583/5552 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163792755389/10000000000000 : ℚ),(16379275539/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751046845419/10000000000000 : ℚ),(37552342271/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10917405861/5000000000000 : ℚ),(21834811723/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(5594280691/2500000000000 : ℚ),(4475424553/2000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(2978935389091/5000000000000 : ℚ),(5957870778183/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-2124976383009/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (3062323632709/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(80374356150719/40720000000000000 : ℚ), (-7310981613803/1585000000000000 : ℚ), (-3084585369708821/3830000000000000 : ℚ)]
          pairSlope := ![(1208514392613/5090000000000000 : ℚ), (19215855640323/173359375000000 : ℚ), (50583700625983/29921875000000 : ℚ)]
          pairLower := ![(-67/648 : ℚ), (7/162 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(101/968 : ℚ), (889/3456 : ℚ), (4583/5552 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37946006839/2500000000000 : ℚ),(151784027357/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(695982643797/10000000000000 : ℚ),(347991321899/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19492809623/10000000000000 : ℚ),(2436601203/1250000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(799441219/400000000000 : ℚ),(4996507619/2500000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(1475251646831/2500000000000 : ℚ),(236040263493/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-1534164126593/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (9923211658899/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(6400556316107683/3206110000000000000 : ℚ), (-7790890512841/1585000000000000 : ℚ), (-26333923181557843/26210000000000000 : ℚ)]
          pairSlope := ![(39828380516397/2003818750000000 : ℚ), (20551380642027/173359375000000 : ℚ), (797511477650031/409531250000000 : ℚ)]
          pairLower := ![(-173/2592 : ℚ), (7/162 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(1333/9680 : ℚ), (889/3456 : ℚ), (2453/2776 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56403092889/2500000000000 : ℚ),(225612371557/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459407947171/5000000000000 : ℚ),(918815894343/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3348728901/5000000000000 : ℚ),(6697457803/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(11833628943/2500000000000 : ℚ),(47334515773/10000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(895077924891/1250000000000 : ℚ),(7160623399129/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-2944405816251/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (3768668141689/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2874955860957339/1603055000000000000 : ℚ), (-7310981613803/1585000000000000 : ℚ), (-26848877752114657/26210000000000000 : ℚ)]
          pairSlope := ![(362809463306301/20038187500000000 : ℚ), (19215855640323/173359375000000 : ℚ), (100571361861123/51191406250000 : ℚ)]
          pairLower := ![(-173/2592 : ℚ), (7/162 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(1333/9680 : ℚ), (889/3456 : ℚ), (2453/2776 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210314701159/10000000000000 : ℚ),(5257867529/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(856515486747/10000000000000 : ℚ),(214128871687/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2924829441/5000000000000 : ℚ),(5849658883/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(42867255383/10000000000000 : ℚ),(5358406923/1250000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(142329437613/200000000000 : ℚ),(7116471880651/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 0 (7/8 : ℚ)
private def cell1101RightLower : Fin 4 → ℚ := Function.update cell110RightLower 0 (7/8 : ℚ)

private def cell11010Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-17768333125733/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (84200410369449/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(443007333216393/553287500000000000 : ℚ), (-129128225422261/5225000000000000 : ℚ), (-1196245655798219137/921595000000000000 : ℚ)]
        pairSlope := ![(472161470419639/8645117187500000 : ℚ), (36821909726343/163281250000000 : ℚ), (26294018141552967/11519937500000000 : ℚ)]
        pairLower := ![(-7/484 : ℚ), (109/864 : ℚ), (599/694 : ℚ)]
        pairUpper := ![(1699/8992 : ℚ), (1699/5184 : ℚ), (5917/6240 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130649508277/2500000000000 : ℚ),(522598033109/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1559266858693/10000000000000 : ℚ),(779633429347/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(21563151/2000000000000 : ℚ),(26953939/2500000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(6720194614033/10000000000000 : ℚ),(3360097307017/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(111201364867/10000000000000 : ℚ),(27800341217/2500000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(2165787553633/2500000000000 : ℚ),(8663150214533/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-6927207114237/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (32479212843231/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(20348961984117/27664375000000000 : ℚ), (-24704468132609/1045000000000000 : ℚ), (-612677198740203867/460797500000000000 : ℚ)]
        pairSlope := ![(17378736950289/345804687500000 : ℚ), (6991550082963/32656250000000 : ℚ), (26649807398776653/11519937500000000 : ℚ)]
        pairLower := ![(-7/484 : ℚ), (109/864 : ℚ), (599/694 : ℚ)]
        pairUpper := ![(1699/8992 : ℚ), (1699/5184 : ℚ), (5917/6240 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247400254079/5000000000000 : ℚ),(494800508159/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147632785651/1000000000000 : ℚ),(1476327856511/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(87235823/10000000000000 : ℚ),(5452239/625000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(6670912094747/10000000000000 : ℚ),(1667728023687/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(102312093623/10000000000000 : ℚ),(12789011703/1250000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(2160039547347/2500000000000 : ℚ),(8640158189389/10000000000000 : ℚ)⟩] }
    )
    (.split 2 (-5/32 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-18001332698099/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (84893929068537/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-574728065919481/477570000000000000 : ℚ), (-33918311650019/1843750000000000 : ℚ), (-367042750783473/237500000000000 : ℚ)]
          pairSlope := ![(2256631464199607/44772187500000000 : ℚ), (631767099177/3601074218750 : ℚ), (604542750783473/237500000000000 : ℚ)]
          pairLower := ![(3/121 : ℚ), (109/864 : ℚ), (1293/1388 : ℚ)]
          pairUpper := ![(1407/8992 : ℚ), (2783/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529450961707/10000000000000 : ℚ),(132362740427/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(314421959513/2000000000000 : ℚ),(786054898783/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(231034529/5000000000000 : ℚ),(462069059/10000000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(412890093547/500000000000 : ℚ),(8257801870941/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13366326133/2000000000000 : ℚ),(33415815333/5000000000000 : ℚ)⟩, ⟨(57390391019/2000000000000 : ℚ),(35868994387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-7019738281721/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (32754630038317/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16435181900393/14924062500000000 : ℚ), (-16105259760007/921875000000000 : ℚ), (-188591318075267/118750000000000 : ℚ)]
          pairSlope := ![(257251867282861/5596523437500000 : ℚ), (9517436326467/57617187500000 : ℚ), (307341318075267/118750000000000 : ℚ)]
          pairLower := ![(3/121 : ℚ), (109/864 : ℚ), (1293/1388 : ℚ)]
          pairUpper := ![(1407/8992 : ℚ), (2783/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31338117329/625000000000 : ℚ),(100281975453/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488846819923/10000000000000 : ℚ),(372211704981/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(384081759/10000000000000 : ℚ),(2400511/62500000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(8228580299277/10000000000000 : ℚ),(4114290149639/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(60912152647/10000000000000 : ℚ),(7614019081/1250000000000 : ℚ)⟩, ⟨(268689131149/10000000000000 : ℚ),(5373782623/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-26467016087821/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (108212352200991/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1494063409349909/143861250000000000 : ℚ), (-1169737402741429/28210000000000000 : ℚ), (-342022489237647/219687500000000 : ℚ)]
          pairSlope := ![(1351961780850307/10789593750000000 : ℚ), (1905176446389/6887207031250 : ℚ), (561709989237647/219687500000000 : ℚ)]
          pairLower := ![(237/2420 : ℚ), (1325/6912 : ℚ), (10401/11104 : ℚ)]
          pairUpper := ![(1011/4496 : ℚ), (1699/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19461041241/250000000000 : ℚ),(778441649641/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1001966224083/5000000000000 : ℚ),(2003932448167/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18859016743/10000000000000 : ℚ),(2357377093/1250000000000 : ℚ)⟩, ⟨(2312505623/200000000000 : ℚ),(115625281151/10000000000000 : ℚ)⟩, ⟨(4190619612049/5000000000000 : ℚ),(8381239224099/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-10394922345987/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (42050668820897/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-187307238346511/19181500000000000 : ℚ), (-1125942704513433/28210000000000000 : ℚ), (-351517565289661/219687500000000 : ℚ)]
          pairSlope := ![(840544455234649/7193062500000000 : ℚ), (29063497997169/110195312500000 : ℚ), (571205065289661/219687500000000 : ℚ)]
          pairLower := ![(237/2420 : ℚ), (1325/6912 : ℚ), (10401/11104 : ℚ)]
          pairUpper := ![(1011/4496 : ℚ), (1699/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(742494453283/10000000000000 : ℚ),(185623613321/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1911394037313/10000000000000 : ℚ),(955697018657/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134324639/80000000000 : ℚ),(4197644969/2500000000000 : ℚ)⟩, ⟨(106459251701/10000000000000 : ℚ),(53229625851/5000000000000 : ℚ)⟩, ⟨(1044234486567/1250000000000 : ℚ),(8353875892537/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell11010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell1101LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11010Data) reserveBounds (by decide +kernel)

private def cell11011LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (7/8 : ℚ)
private def cell11011RightLower : Fin 4 → ℚ := Function.update cell1101RightLower 3 (7/8 : ℚ)

private def cell110110Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-7502316983233/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (9785400025077/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(10517461799287/20913125000000000 : ℚ), (-47685017306123/15395000000000000 : ℚ), (-2130067735141507/1720000000000000 : ℚ)]
        pairSlope := ![(29532817841967/2091312500000000 : ℚ), (9197937684873/120273437500000 : ℚ), (71494628551787/32250000000000 : ℚ)]
        pairLower := ![(-13/432 : ℚ), (7/162 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(237/2420 : ℚ), (1325/6912 : ℚ), (10401/11104 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110328190929/5000000000000 : ℚ),(220656381859/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(906055557877/10000000000000 : ℚ),(453027778939/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(779544541/10000000000000 : ℚ),(389772271/5000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(18859016743/10000000000000 : ℚ),(2357377093/1250000000000 : ℚ)⟩, ⟨(2312505623/200000000000 : ℚ),(115625281151/10000000000000 : ℚ)⟩, ⟨(4190619612049/5000000000000 : ℚ),(8381239224099/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-115141690889/3200000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (18574006481283/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(18600609002789/41826250000000000 : ℚ), (-44176841216721/15395000000000000 : ℚ), (-21800268531607/17200000000000 : ℚ)]
        pairSlope := ![(52717290365223/4182625000000000 : ℚ), (2119967244801/30068359375000 : ℚ), (45250290121753/20156250000000 : ℚ)]
        pairLower := ![(-13/432 : ℚ), (7/162 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(237/2420 : ℚ), (1325/6912 : ℚ), (10401/11104 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2056101623/100000000000 : ℚ),(205610162301/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211068255469/2500000000000 : ℚ),(844273021877/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(327140203/5000000000000 : ℚ),(654280407/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(134324639/80000000000 : ℚ),(4197644969/2500000000000 : ℚ)⟩, ⟨(106459251701/10000000000000 : ℚ),(53229625851/5000000000000 : ℚ)⟩, ⟨(1044234486567/1250000000000 : ℚ),(8353875892537/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-538792720307/8000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (14145204451347/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3723805646112089/1295405000000000000 : ℚ), (-11367563172211/737500000000000 : ℚ), (-8123998953719579/6392500000000000 : ℚ)]
        pairSlope := ![(134620954013601/2024070312500000 : ℚ), (3672749243817/23046875000000 : ℚ), (11249256914581/4994140625000 : ℚ)]
        pairLower := ![(163/3456 : ℚ), (149/1296 : ℚ), (219/256 : ℚ)]
        pairUpper := ![(207/1210 : ℚ), (889/3456 : ℚ), (5229/5552 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(396171117871/10000000000000 : ℚ),(24760694867/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(654870576451/5000000000000 : ℚ),(1309741152903/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2622753351/10000000000000 : ℚ),(327844169/1250000000000 : ℚ)⟩, ⟨(29078327299/10000000000000 : ℚ),(290783273/100000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(85035336157/10000000000000 : ℚ),(42517668079/5000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(8505831944931/10000000000000 : ℚ),(2126457986233/2500000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-5224511788647/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (27142073438161/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1717972259853507/647702500000000000 : ℚ), (-43057754618357/2950000000000000 : ℚ), (-33273781908306243/25570000000000000 : ℚ)]
        pairSlope := ![(123490454989077/2024070312500000 : ℚ), (431132265117/2880859375000 : ℚ), (341911654414543/149824218750000 : ℚ)]
        pairLower := ![(163/3456 : ℚ), (149/1296 : ℚ), (219/256 : ℚ)]
        pairUpper := ![(207/1210 : ℚ), (889/3456 : ℚ), (5229/5552 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373179413473/10000000000000 : ℚ),(186589706737/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49349224433/400000000000 : ℚ),(616865305413/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2251324741/10000000000000 : ℚ),(1125662371/5000000000000 : ℚ)⟩, ⟨(1304873731/500000000000 : ℚ),(26097474621/10000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(77850011603/10000000000000 : ℚ),(19462502901/2500000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(265011840781/312500000000 : ℚ),(8480378904993/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell110110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1101RightLower) (realVector cell11011LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110110Data) reserveBounds (by decide +kernel)

private def cell110111LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 2 (-5/32 : ℚ)
private def cell110111RightLower : Fin 4 → ℚ := Function.update cell11011RightLower 2 (-5/32 : ℚ)

private def cell1101110Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-11829416591559/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (65173212507123/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-114684027628393/205990500000000000 : ℚ), (-76204700426053/11095000000000000 : ℚ), (-729321130660907/475000000000000 : ℚ)]
        pairSlope := ![(954381203965739/25748812500000000 : ℚ), (8333970786873/86679687500000 : ℚ), (1204321130660907/475000000000000 : ℚ)]
        pairLower := ![(11/716 : ℚ), (439/5184 : ℚ), (1207/1302 : ℚ)]
        pairUpper := ![(2599/19360 : ℚ), (1325/6912 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(347924017397/10000000000000 : ℚ),(173962008699/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301727835681/2500000000000 : ℚ),(48276453709/400000000000 : ℚ)⟩]
        lowerPowers := ![⟨(126909779/10000000000000 : ℚ),(6345489/500000000000 : ℚ)⟩, ⟨(12736752917/10000000000000 : ℚ),(6368376459/5000000000000 : ℚ)⟩, ⟨(4075022173071/5000000000000 : ℚ),(8150044346143/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(441908649/100000000000 : ℚ),(44190864901/10000000000000 : ℚ)⟩, ⟨(2312505623/200000000000 : ℚ),(115625281151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-4577231700717/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (4990206268179/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-65001709333537/128744062500000000 : ℚ), (-20313312646791/3170000000000000 : ℚ), (-187345494161219/118750000000000 : ℚ)]
        pairSlope := ![(431733144730393/12874406250000000 : ℚ), (1101618246627/12382812500000 : ℚ), (306095494161219/118750000000000 : ℚ)]
        pairLower := ![(11/716 : ℚ), (439/5184 : ℚ), (1207/1302 : ℚ)]
        pairUpper := ![(2599/19360 : ℚ), (1325/6912 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163472560739/5000000000000 : ℚ),(326945121479/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(567068894111/5000000000000 : ℚ),(1134137788223/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(20599139/2000000000000 : ℚ),(6437231/625000000000 : ℚ)⟩, ⟨(703604677/625000000000 : ℚ),(11257674833/10000000000000 : ℚ)⟩, ⟨(8119228914523/10000000000000 : ℚ),(2029807228631/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(39969392549/10000000000000 : ℚ),(799387851/200000000000 : ℚ)⟩, ⟨(106459251701/10000000000000 : ℚ),(53229625851/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 0 (31/32 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-8664855336981/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (53572502920977/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-648299096211517/2449264000000000000 : ℚ), (-32464284562003/9267500000000000 : ℚ), (-7986621478288110349/5469815000000000000 : ℚ)]
            pairSlope := ![(75845784227298883/3061580000000000000 : ℚ), (4641754036509/72402343750000 : ℚ), (209770173775598877/85465859375000000 : ℚ)]
            pairLower := ![(111/10196 : ℚ), (221/3456 : ℚ), (1164/1259 : ℚ)]
            pairUpper := ![(535/5012 : ℚ), (6359/41472 : ℚ), (20129/20832 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12742434319/500000000000 : ℚ),(254848686381/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39683335497/400000000000 : ℚ),(496041693713/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5007391/1000000000000 : ℚ),(50073911/10000000000000 : ℚ)⟩, ⟨(5966368287/10000000000000 : ℚ),(186449009/312500000000 : ℚ)⟩, ⟨(1618205121021/2000000000000 : ℚ),(4045512802553/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23797171649/10000000000000 : ℚ),(475943433/200000000000 : ℚ)⟩, ⟨(15817993419/2500000000000 : ℚ),(63271973677/10000000000000 : ℚ)⟩, ⟨(9114782902917/10000000000000 : ℚ),(4557391451459/5000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-3333474568113/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (20391894204363/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1452507408899021/6123160000000000000 : ℚ), (-29928352653437/9267500000000000 : ℚ), (-1261305855709845031/841510000000000000 : ℚ)]
            pairSlope := ![(33916994446357939/1530790000000000000 : ℚ), (424516070097/7240234375000 : ℚ), (65556290040216129/26297187500000000 : ℚ)]
            pairLower := ![(111/10196 : ℚ), (221/3456 : ℚ), (1164/1259 : ℚ)]
            pairUpper := ![(535/5012 : ℚ), (6359/41472 : ℚ), (20129/20832 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59526331573/2500000000000 : ℚ),(238105326293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28965758813/312500000000 : ℚ),(926904282017/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4993053/1250000000000 : ℚ),(1597777/400000000000 : ℚ)⟩, ⟨(1039994351/2000000000000 : ℚ),(1299992939/2500000000000 : ℚ)⟩, ⟨(4029674270903/5000000000000 : ℚ),(8059348541807/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10639285999/5000000000000 : ℚ),(21278571999/10000000000000 : ℚ)⟩, ⟨(92174981/16000000000 : ℚ),(28804681563/5000000000000 : ℚ)⟩, ⟨(9099151387459/10000000000000 : ℚ),(454957569373/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-401133460501/8000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (58735816125453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-98855823713206901/96844430000000000000 : ℚ), (-32464284562003/9267500000000000 : ℚ), (-191683619430253/118750000000000 : ℚ)]
            pairSlope := ![(112232827066604097/3026388437500000000 : ℚ), (4641754036509/72402343750000 : ℚ), (310433619430253/118750000000000 : ℚ)]
            pairLower := ![(301/10196 : ℚ), (221/3456 : ℚ), (2423/2518 : ℚ)]
            pairUpper := ![(4983/40096 : ℚ), (6359/41472 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36868884237/1250000000000 : ℚ),(294951073897/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1087700298619/10000000000000 : ℚ),(54385014931/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18505849/250000000000 : ℚ),(740233961/10000000000000 : ℚ)⟩, ⟨(5966368287/10000000000000 : ℚ),(186449009/312500000000 : ℚ)⟩, ⟨(9013713679331/10000000000000 : ℚ),(2253428419833/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(15817993419/2500000000000 : ℚ),(63271973677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-3868477311913/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (22417850327983/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17931095296781031/19368886000000000000 : ℚ), (-29928352653437/9267500000000000 : ℚ), (-78853537022021/47500000000000 : ℚ)]
            pairSlope := ![(25317066150947669/756597109375000000 : ℚ), (424516070097/7240234375000 : ℚ), (126353537022021/47500000000000 : ℚ)]
            pairLower := ![(301/10196 : ℚ), (221/3456 : ℚ), (2423/2518 : ℚ)]
            pairUpper := ![(4983/40096 : ℚ), (6359/41472 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34539975999/1250000000000 : ℚ),(276319807993/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(509496598363/5000000000000 : ℚ),(1018993196727/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(310345779/5000000000000 : ℚ),(620691559/10000000000000 : ℚ)⟩, ⟨(1039994351/2000000000000 : ℚ),(1299992939/2500000000000 : ℚ)⟩, ⟨(8996397640809/10000000000000 : ℚ),(899639764081/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(92174981/16000000000 : ℚ),(28804681563/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-1454015531717/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (47967837490197/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-455457472844533/3163060000000000000 : ℚ), (-13503886496767/7543000000000000 : ℚ), (-1123937962156153/774000000000000 : ℚ)]
            pairSlope := ![(2189331510048837/98845625000000000 : ℚ), (1702453300623/36831054687500 : ℚ), (147908082605257/60468750000000 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (7/162 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(8345/81568 : ℚ), (3709/27648 : ℚ), (19441/20144 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106912906743/5000000000000 : ℚ),(213825813487/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177658657371/2000000000000 : ℚ),(111036660857/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2549339/2000000000000 : ℚ),(1593337/1250000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21220109641/10000000000000 : ℚ),(10610054821/5000000000000 : ℚ)⟩, ⟨(44106378883/10000000000000 : ℚ),(11026594721/2500000000000 : ℚ)⟩, ⟨(454272869853/500000000000 : ℚ),(9085457397061/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-2787811185541/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (18199281747889/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-81376695710697/632612000000000000 : ℚ), (-12328201265197/7543000000000000 : ℚ), (-51913661164857571/34830000000000000 : ℚ)]
            pairSlope := ![(1953621178529769/98845625000000000 : ℚ), (3087886243671/73662109375000 : ℚ), (1351900786962743/544218750000000 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (7/162 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(8345/81568 : ℚ), (3709/27648 : ℚ), (19441/20144 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99564685197/5000000000000 : ℚ),(39825874079/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(827240079449/10000000000000 : ℚ),(16544801589/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9913757/10000000000000 : ℚ),(4956879/5000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(18934025159/10000000000000 : ℚ),(473350629/250000000000 : ℚ)⟩, ⟨(4986445451/1250000000000 : ℚ),(39891563609/10000000000000 : ℚ)⟩, ⟨(4534667464689/5000000000000 : ℚ),(9069334929379/10000000000000 : ℚ)⟩] }
        )
        (.split 2 (-13/64 : ℚ)
          (.cell
            { offset := ![(-1234572471923/40000000000000 : ℚ), (-305949118125173/200000000000000 : ℚ), (-17/10 : ℚ), (-7251676953683/200000000000000 : ℚ)]
              slope := ![(-43272641611809/200000000000000 : ℚ), (505286872925301/200000000000000 : ℚ), (27/10 : ℚ), (47891359854603/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-379808756937/831123200000000 : ℚ), (-52678228709587/46315000000000000 : ℚ), (-314681853361/195312500000 : ℚ)]
              pairSlope := ![(6570946193283/324657500000000 : ℚ), (351819600984/11307373046875 : ℚ), (509994353361/195312500000 : ℚ)]
              pairLower := ![(43/1728 : ℚ), (7/162 : ℚ), (123/128 : ℚ)]
              pairUpper := ![(13679/163136 : ℚ), (5477/55296 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(2249625868567/2500000000000 : ℚ),(8998503474269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213284616283/10000000000000 : ℚ),(53321154071/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(9357164313431/10000000000000 : ℚ),(1169645539179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110859629293/1250000000000 : ℚ),(177375406869/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(233327937/5000000000000 : ℚ),(3733247/80000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(12401158499/10000000000000 : ℚ),(24802317/20000000000 : ℚ)⟩, ⟨(19444302373/10000000000000 : ℚ),(9722151187/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-2359908222011/80000000000000 : ℚ), (-125733100753299/80000000000000 : ℚ), (-7/4 : ℚ), (-556124936841/16000000000000 : ℚ)]
              slope := ![(-3273646085281/16000000000000 : ℚ), (41091144144919/16000000000000 : ℚ), (11/4 : ℚ), (18169412966749/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1057525675612389/2597260000000000000 : ℚ), (-47542739261417/46315000000000000 : ℚ), (-323618366037/195312500000 : ℚ)]
              pairSlope := ![(727298605610541/40582187500000000 : ℚ), (629854445853/22614746093750 : ℚ), (518930866037/195312500000 : ℚ)]
              pairLower := ![(43/1728 : ℚ), (7/162 : ℚ), (123/128 : ℚ)]
              pairUpper := ![(13679/163136 : ℚ), (5477/55296 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(8980935768091/10000000000000 : ℚ),(2245233942023/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19861604887/1000000000000 : ℚ),(198616048871/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(2334724099143/2500000000000 : ℚ),(9338896396573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825882407579/10000000000000 : ℚ),(41294120379/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(387965379/10000000000000 : ℚ),(19398269/500000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(5477816623/5000000000000 : ℚ),(10955633247/10000000000000 : ℚ)⟩, ⟨(17321472843/10000000000000 : ℚ),(4330368211/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-9864032965549/200000000000000 : ℚ)]
              slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (58128056544213/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-94780807383510493/40941130000000000000 : ℚ), (-21437017458767/5708750000000000 : ℚ), (-151750956019/93994140625 : ℚ)]
              pairSlope := ![(231856833056886/4997696533203125 : ℚ), (678694341123/11149902343750 : ℚ), (245745096644/93994140625 : ℚ)]
              pairLower := ![(1699/27648 : ℚ), (205/2592 : ℚ), (1971/2048 : ℚ)]
              pairUpper := ![(9751/81568 : ℚ), (3709/27648 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36264827079/1250000000000 : ℚ),(290118616633/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1076445491559/10000000000000 : ℚ),(26911137289/250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(107166753/200000000000 : ℚ),(5358337651/10000000000000 : ℚ)⟩, ⟨(10590608951/10000000000000 : ℚ),(1323826119/1250000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(16154712353/5000000000000 : ℚ),(32309424707/10000000000000 : ℚ)⟩, ⟨(44106378883/10000000000000 : ℚ),(11026594721/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-3803932583273/80000000000000 : ℚ)]
              slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (22179099115107/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-86559317215249041/40941130000000000000 : ℚ), (-39471709592143/11417500000000000 : ℚ), (-499412079/300781250 : ℚ)]
              pairSlope := ![(839407492576089/19990786132812500 : ℚ), (19804655601/356796875000 : ℚ), (800193329/300781250 : ℚ)]
              pairLower := ![(1699/27648 : ℚ), (205/2592 : ℚ), (1971/2048 : ℚ)]
              pairUpper := ![(9751/81568 : ℚ), (3709/27648 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33963683779/1250000000000 : ℚ),(271709470233/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252035217217/2500000000000 : ℚ),(1008140868869/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(291297379/625000000000 : ℚ),(932151613/2000000000000 : ℚ)⟩, ⟨(9328823483/10000000000000 : ℚ),(2332205871/2500000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩]
              upperPowers := ![⟨(581079679/200000000000 : ℚ),(29053983951/10000000000000 : ℚ)⟩, ⟨(4986445451/1250000000000 : ℚ),(39891563609/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell1101110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11011RightLower) (realVector cell110111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1101110Data) reserveBounds (by decide +kernel)

private def cell1101111Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3804645974887/40000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (87897171347901/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10715284313355863/1331090000000000000 : ℚ), (-951591102770779/43090000000000000 : ℚ), (-84994732850551/54921875000000 : ℚ)]
        pairSlope := ![(27731506691273/259978515625000 : ℚ), (3898515215637/21040039062500 : ℚ), (139916607850551/54921875000000 : ℚ)]
        pairLower := ![(511/5728 : ℚ), (6359/41472 : ℚ), (9713/10416 : ℚ)]
        pairUpper := ![(1979/9680 : ℚ), (889/3456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(559506761011/10000000000000 : ℚ),(139876690253/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1627725395331/10000000000000 : ℚ),(406931348833/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3664952193/2500000000000 : ℚ),(14659808773/10000000000000 : ℚ)⟩, ⟨(15817993419/2500000000000 : ℚ),(63271973677/10000000000000 : ℚ)⟩, ⟨(8280594680791/10000000000000 : ℚ),(1035074335099/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-7425822850107/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (33948065393759/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-30082618155304133/3993270000000000000 : ℚ), (-905238920165291/43090000000000000 : ℚ), (-43672463805701/27460937500000 : ℚ)]
        pairSlope := ![(2470995464334749/24957937500000000 : ℚ), (587713105431/3366406250000 : ℚ), (71133401305701/27460937500000 : ℚ)]
        pairLower := ![(511/5728 : ℚ), (6359/41472 : ℚ), (9713/10416 : ℚ)]
        pairUpper := ![(1979/9680 : ℚ), (889/3456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(530415917863/10000000000000 : ℚ),(66301989733/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(771546940767/5000000000000 : ℚ),(308618776307/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2598239587/2000000000000 : ℚ),(811949871/625000000000 : ℚ)⟩, ⟨(92174981/16000000000 : ℚ),(28804681563/5000000000000 : ℚ)⟩, ⟨(8251713639183/10000000000000 : ℚ),(515732102449/625000000000 : ℚ)⟩]
        upperPowers := ![⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 2 (-7/64 : ℚ)
      (.cell
        { offset := ![(-1459567171677/200000000000000 : ℚ), (-278851364651761/200000000000000 : ℚ), (-17/10 : ℚ), (-2621148591677/40000000000000 : ℚ)]
          slope := ![(-3490840238859/40000000000000 : ℚ), (476627154022449/200000000000000 : ℚ), (27/10 : ℚ), (13903258090653/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1274332541088187/255639875000000000 : ℚ), (-147098189783587/15072500000000000 : ℚ), (-1110695479559/722656250000 : ℚ)]
          pairSlope := ![(24111862822719/319549843750000 : ℚ), (6487016101983/58876953125000 : ℚ), (1833351729559/722656250000 : ℚ)]
          pairLower := ![(1681/20736 : ℚ), (149/1296 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(12813/80192 : ℚ), (15565/82944 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(164030214501/200000000000 : ℚ),(8201510725051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192731514093/5000000000000 : ℚ),(385463028187/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(8826428778193/10000000000000 : ℚ),(4413214389097/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1287338712097/10000000000000 : ℚ),(643669356049/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11320754409/10000000000000 : ℚ),(1132075441/1000000000000 : ℚ)⟩, ⟨(29078327299/10000000000000 : ℚ),(290783273/100000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70713675159/10000000000000 : ℚ),(1767841879/250000000000 : ℚ)⟩, ⟨(54582472921/5000000000000 : ℚ),(109164945843/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-543294305397/80000000000000 : ℚ), (-114400345121283/80000000000000 : ℚ), (-7/4 : ℚ), (-5080719977477/80000000000000 : ℚ)]
          slope := ![(-6428221697293/80000000000000 : ℚ), (193469782665841/80000000000000 : ℚ), (11/4 : ℚ), (26664288836449/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-94444411327665757/20451190000000000000 : ℚ), (-551246224764263/60290000000000000 : ℚ), (-1141267055761/722656250000 : ℚ)]
          pairSlope := ![(5534766499950513/79887460937500000 : ℚ), (752354496639/7359619140625 : ℚ), (1863923305761/722656250000 : ℚ)]
          pairLower := ![(1681/20736 : ℚ), (149/1296 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(12813/80192 : ℚ), (15565/82944 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(8171453222947/10000000000000 : ℚ),(2042863305737/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181454284909/5000000000000 : ℚ),(362908569819/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1758816206053/2000000000000 : ℚ),(4397040515133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1212013128929/10000000000000 : ℚ),(121201312893/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9984297323/10000000000000 : ℚ),(2496074331/2500000000000 : ℚ)⟩, ⟨(1304873731/500000000000 : ℚ),(26097474621/10000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8064722183/1250000000000 : ℚ),(12903555493/2000000000000 : ℚ)⟩, ⟨(25101022893/2500000000000 : ℚ),(100404091573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-450580350969/200000000000000 : ℚ), (-281231557782437/200000000000000 : ℚ), (-17/10 : ℚ), (-16819878679869/200000000000000 : ℚ)]
          slope := ![(-8327303169921/200000000000000 : ℚ), (479184673809339/200000000000000 : ℚ), (27/10 : ℚ), (81341845125741/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-428513263345329147/39992090000000000000 : ℚ), (-51749774617039/2950000000000000 : ℚ), (-53508694469/34667968750 : ℚ)]
          pairSlope := ![(457397775699669/3905477539062500 : ℚ), (1802558434473/11523437500000 : ℚ), (88176663219/34667968750 : ℚ)]
          pairLower := ![(4907/41472 : ℚ), (391/2592 : ℚ), (953/1024 : ℚ)]
          pairUpper := ![(3915/20048 : ℚ), (4603/20736 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(2067879101341/2500000000000 : ℚ),(1654303281073/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3864861829/78125000000 : ℚ),(494702314113/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(554611890983/625000000000 : ℚ),(8873790255729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1506330465291/10000000000000 : ℚ),(376582616323/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3928031157/1250000000000 : ℚ),(31424249257/10000000000000 : ℚ)⟩, ⟨(30271417431/5000000000000 : ℚ),(60542834863/10000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(30389526479/2500000000000 : ℚ),(121558105917/10000000000000 : ℚ)⟩, ⟨(171811874027/10000000000000 : ℚ),(42952968507/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-164108283651/80000000000000 : ℚ), (-115394994269237/80000000000000 : ℚ), (-7/4 : ℚ), (-6550782221407/80000000000000 : ℚ)]
          slope := ![(-3000837186457/80000000000000 : ℚ), (38907706815791/16000000000000 : ℚ), (11/4 : ℚ), (6268940102293/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20109000511253741/1999604500000000000 : ℚ), (-244935352647291/14750000000000000 : ℚ), (-219942628351/138671875000 : ℚ)]
          pairSlope := ![(1700658392494509/15621910156250000 : ℚ), (8446414506057/57617187500000 : ℚ), (358614503351/138671875000 : ℚ)]
          pairLower := ![(4907/41472 : ℚ), (391/2592 : ℚ), (953/1024 : ℚ)]
          pairUpper := ![(3915/20048 : ℚ), (4603/20736 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(4121249795329/5000000000000 : ℚ),(8242499590659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(467913015813/10000000000000 : ℚ),(233956507907/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(552666289997/625000000000 : ℚ),(8842660639953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1424759114157/10000000000000 : ℚ),(712379557079/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14121732127/5000000000000 : ℚ),(5648692851/2000000000000 : ℚ)⟩, ⟨(1101589623/200000000000 : ℚ),(55079481151/10000000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(112025517819/10000000000000 : ℚ),(5601275891/500000000000 : ℚ)⟩, ⟨(159356203447/10000000000000 : ℚ),(19919525431/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1101111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110111RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1101111Data) reserveBounds (by decide +kernel)

private theorem cell110111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11011RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 2 cell1101110Proof cell1101111Proof

private theorem cell11011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1101RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell110110Proof cell110111Proof

private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 0 cell11010Proof cell11011Proof

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-30309176275863/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (117853531250409/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-69982404502116481/6297530000000000000 : ℚ), (-1837600681746071/19610000000000000 : ℚ), (-210863411011869081/199547500000000000 : ℚ)]
          pairSlope := ![(3300675981732173/19679781250000000 : ℚ), (1110070960722/2393798828125 : ℚ), (8040257997902403/3990950000000000 : ℚ)]
          pairLower := ![(687/9680 : ℚ), (889/3456 : ℚ), (1065/1388 : ℚ)]
          pairUpper := ![(85/281 : ℚ), (1157/2592 : ℚ), (1427/1560 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(891446361053/10000000000000 : ℚ),(445723180527/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2182472800933/10000000000000 : ℚ),(1091236400467/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(790532493/1000000000000 : ℚ),(7905324931/10000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(4890940533353/10000000000000 : ℚ),(2445470266677/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(198104362811/5000000000000 : ℚ),(396208725623/10000000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(1965388092577/2500000000000 : ℚ),(7861552370309/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-11933849896399/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (9182455563039/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-33174766437180967/3148765000000000000 : ℚ), (-448967831490583/4902500000000000 : ℚ), (-860801735060915889/798190000000000000 : ℚ)]
          pairSlope := ![(1556776727950169/9839890625000000 : ℚ), (68777255809899/153203125000000 : ℚ), (40599172855885761/19954750000000000 : ℚ)]
          pairLower := ![(687/9680 : ℚ), (889/3456 : ℚ), (1065/1388 : ℚ)]
          pairUpper := ![(85/281 : ℚ), (1157/2592 : ℚ), (1427/1560 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(852417849741/10000000000000 : ℚ),(426208924871/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260865214859/1250000000000 : ℚ),(2086921718873/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6925861369/10000000000000 : ℚ),(692586137/1000000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(2413294893259/5000000000000 : ℚ),(4826589786519/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(373215494721/10000000000000 : ℚ),(186607747361/5000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(1565320511887/2000000000000 : ℚ),(1956650639859/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-40434294074709/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (141304811321313/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-96916825997497963/3045785000000000000 : ℚ), (-1837600681746071/19610000000000000 : ℚ), (-581513680502237/403750000000000 : ℚ)]
          pairSlope := ![(20212156217544819/76144625000000000 : ℚ), (1110070960722/2393798828125 : ℚ), (985263680502237/403750000000000 : ℚ)]
          pairLower := ![(1333/9680 : ℚ), (889/3456 : ℚ), (2453/2776 : ℚ)]
          pairUpper := ![(813/2248 : ℚ), (1157/2592 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297310985843/2500000000000 : ℚ),(1189243943373/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2616755765209/10000000000000 : ℚ),(261675576521/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11833628943/2500000000000 : ℚ),(47334515773/10000000000000 : ℚ)⟩, ⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(895077924891/1250000000000 : ℚ),(7160623399129/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-16005688921667/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (55342816627131/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-186308845769253421/6091570000000000000 : ℚ), (-448967831490583/4902500000000000 : ℚ), (-596834257414103/403750000000000 : ℚ)]
          pairSlope := ![(19282092925222633/76144625000000000 : ℚ), (68777255809899/153203125000000 : ℚ), (1000584257414103/403750000000000 : ℚ)]
          pairLower := ![(1333/9680 : ℚ), (889/3456 : ℚ), (2453/2776 : ℚ)]
          pairUpper := ![(813/2248 : ℚ), (1157/2592 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1143263494403/10000000000000 : ℚ),(285815873601/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62889564349/250000000000 : ℚ),(2515582573961/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42867255383/10000000000000 : ℚ),(5358406923/1250000000000 : ℚ)⟩, ⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(142329437613/200000000000 : ℚ),(7116471880651/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-20973311008177/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (93467435864139/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1386622554375487/155290000000000000 : ℚ), (-24360748218743/475000000000000 : ℚ), (-18504848849108501/18855000000000000 : ℚ)]
          pairSlope := ![(851818428921141/5580734375000000 : ℚ), (27132343654491/81640625000000 : ℚ), (284012016254123/147304687500000 : ℚ)]
          pairLower := ![(161/2592 : ℚ), (121/648 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(1403/4840 : ℚ), (671/1728 : ℚ), (1255/1388 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308431044237/5000000000000 : ℚ),(24674483539/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216359805241/1250000000000 : ℚ),(1730878441929/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1378971789/2500000000000 : ℚ),(5515887157/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8829035113/250000000000 : ℚ),(353161404521/10000000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(7618798738017/10000000000000 : ℚ),(3809399369009/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-8201856963633/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (7232947634297/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1310969875777649/155290000000000000 : ℚ), (-124069852167/2500000000000 : ℚ), (-18860957719891847/18855000000000000 : ℚ)]
          pairSlope := ![(3206477239351749/22322937500000000 : ℚ), (68496025869/214843750000 : ℚ), (286465394628083/147304687500000 : ℚ)]
          pairLower := ![(161/2592 : ℚ), (121/648 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(1403/4840 : ℚ), (671/1728 : ℚ), (1255/1388 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(146461731493/2500000000000 : ℚ),(585846925973/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1643851735067/10000000000000 : ℚ),(410962933767/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4800372253/10000000000000 : ℚ),(2400186127/5000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(165979271901/5000000000000 : ℚ),(331958543803/10000000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(1516104754993/2000000000000 : ℚ),(3790261887483/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-23802393481401/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (101218702171401/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14685598596937571/785215000000000000 : ℚ), (-553492108063381/14105000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(175932582641937/981518750000000 : ℚ), (14757004377873/55097656250000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(215/1728 : ℚ), (121/648 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(5317/19360 : ℚ), (2231/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70007039651/1000000000000 : ℚ),(700070396511/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1874420410581/10000000000000 : ℚ),(937210205291/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1799640479/500000000000 : ℚ),(35992809581/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(61049979927/2000000000000 : ℚ),(76312474909/2500000000000 : ℚ)⟩, ⟨(94416688851/2000000000000 : ℚ),(14752607633/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-74640316341/640000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (39255762810451/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1744338812596381/98151875000000000 : ℚ), (-266130462695467/7052500000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(165779920788669/981518750000000 : ℚ), (28114137446463/110195312500000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(215/1728 : ℚ), (121/648 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(5317/19360 : ℚ), (2231/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6664313959/100000000000 : ℚ),(666431395901/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89217642751/500000000000 : ℚ),(1784352855021/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16215505401/5000000000000 : ℚ),(32431010803/10000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(286149897837/10000000000000 : ℚ),(143074948919/5000000000000 : ℚ)⟩, ⟨(8922643841/200000000000 : ℚ),(446132192051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-35110205180829/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (129285632850453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-35591242775035349/748307500000000000 : ℚ), (-52033497631181/673000000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
            pairSlope := ![(282099225329361/935384375000000 : ℚ), (20998267397991/52578125000000 : ℚ), (147129870451/60546875000 : ℚ)]
            pairLower := ![(697/3456 : ℚ), (335/1296 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(1669/4840 : ℚ), (671/1728 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64540818347/625000000000 : ℚ),(1032653093553/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2394178386119/10000000000000 : ℚ),(59854459653/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33152740043/2500000000000 : ℚ),(132610960173/10000000000000 : ℚ)⟩, ⟨(259171638789/10000000000000 : ℚ),(25917163879/1000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-2772377585717/16000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (50503221741973/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-68691747958675083/1496615000000000000 : ℚ), (-253160170703847/3365000000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
            pairSlope := ![(1348243198653879/4676921875000000 : ℚ), (20229876962073/52578125000000 : ℚ), (1493999089567/605468750000 : ℚ)]
            pairLower := ![(697/3456 : ℚ), (335/1296 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(1669/4840 : ℚ), (671/1728 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24753371301/250000000000 : ℚ),(990134852041/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2295600988271/10000000000000 : ℚ),(143475061767/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7650545267/625000000000 : ℚ),(122408724273/10000000000000 : ℚ)⟩, ⟨(242219701801/10000000000000 : ℚ),(121109850901/5000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1/4,0] : Fin 4 → ℝ) i) ((![1,0,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesSecondPart002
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
namespace HlawkaHalfEta30HigherFacesSecondPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree HlawkaDualHalfRangeTree

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/10 : ℚ)
private def reserve : ℚ := (27/200 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]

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
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-324827791201/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (-4633814893499/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3287094348057/5781250000000 : ℚ), (3821314724177/250000000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-9068344348057/5781250000000 : ℚ), (1153146441279/15625000000000 : ℚ), (4588718144227/16718750000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-1/7 : ℚ), (0 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (17/56 : ℚ), (107/224 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5800496271/2500000000000 : ℚ),(4640397017/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26328493713/1250000000000 : ℚ),(42125589941/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1311062326921/10000000000000 : ℚ),(655531163461/5000000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-1988459844451/5000000000000 : ℚ), (-11/5 : ℚ), (-1891698583/1000000000000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (-6170251153687/6250000000000 : ℚ), (16/5 : ℚ), (-156116968779/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-717387524827/1156250000000 : ℚ), (131196039241/15625000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-1873637524827/1156250000000 : ℚ), (1404594732149/31250000000000 : ℚ), (3290807468543/16718750000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-1/7 : ℚ), (0 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (17/56 : ℚ), (107/224 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(1807690767681/10000000000000 : ℚ),(903845383841/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8598629921/10000000000000 : ℚ),(4299314961/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(3085125576843/10000000000000 : ℚ),(771281394211/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78058484389/10000000000000 : ℚ),(7805848439/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(78976546983/1250000000000 : ℚ),(126362475173/2000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(940230705297/10000000000000 : ℚ),(470115352649/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-1197412949/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (364925850377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-225510844443163/1270000000000000 : ℚ), (3821314724177/250000000000000 : ℚ), (-70156318183603/450000000000000 : ℚ)]
          pairSlope := ![(-4374093951213/4960937500000 : ℚ), (1153146441279/15625000000000 : ℚ), (2503125227939/3515625000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-1/7 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (17/56 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10691187/250000000000 : ℚ),(427647481/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16587538653/10000000000000 : ℚ),(8293769327/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-86045336051/25000000000000 : ℚ), (-11/5 : ℚ), (-22672813/1250000000000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (-9423574771/250000000000 : ℚ), (16/5 : ℚ), (6395856779/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-212892857713993/1270000000000000 : ℚ), (131196039241/15625000000000 : ℚ), (-12505022565833/90000000000000 : ℚ)]
          pairSlope := ![(-15907296175351/19843750000000 : ℚ), (1404594732149/31250000000000 : ℚ), (1696345097083/2812500000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-1/7 : ℚ), (1/4 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (17/56 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82446591/10000000000000 : ℚ),(322057/39062500000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(117794684637/10000000000000 : ℚ),(58897342319/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3197928389/10000000000000 : ℚ),(319792839/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(317720686931/1250000000000 : ℚ),(2541765495449/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-406632469429/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (5345831157139/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7939603712521/170000000000000 : ℚ), (-291654402187/13750000000000 : ℚ), (-5550819018929/57500000000000 : ℚ)]
          pairSlope := ![(-2730916349747/5312500000000 : ℚ), (8437722503889/27500000000000 : ℚ), (1021136251037/1796875000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/14 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-3/32 : ℚ), (13/28 : ℚ), (67/112 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14522588193/5000000000000 : ℚ),(29045176387/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60748081331/2500000000000 : ℚ),(9719693013/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(2434199366619/10000000000000 : ℚ),(121709968331/500000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-1437359454253/50000000000000 : ℚ), (-11/5 : ℚ), (-24567635307/10000000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (-1013674987009/6250000000000 : ℚ), (16/5 : ℚ), (186848325543/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-3282230084627/85000000000000 : ℚ), (-337789056207/22000000000000 : ℚ), (-18702974032683/230000000000000 : ℚ)]
          pairSlope := ![(-138577259911/332031250000 : ℚ), (1198814860467/5500000000000 : ℚ), (6595909882387/14375000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (1/14 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-3/32 : ℚ), (13/28 : ℚ), (67/112 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(65334520647/5000000000000 : ℚ),(26133808259/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2791776739/2500000000000 : ℚ),(11167106957/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(1979833959/39062500000 : ℚ),(101367498701/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93424162771/10000000000000 : ℚ),(23356040693/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1931708968267/10000000000000 : ℚ),(482927242067/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-2382354241397/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (16467131918787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(16154534541061/1150000000000000 : ℚ), (-291654402187/13750000000000 : ℚ), (-20632158826211/63750000000000 : ℚ)]
          pairSlope := ![(-7796505551723/35937500000000 : ℚ), (8437722503889/27500000000000 : ℚ), (814034014717/796875000000 : ℚ)]
          pairLower := ![(-101/224 : ℚ), (1/14 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (13/28 : ℚ), (41/56 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85084080049/5000000000000 : ℚ),(170168160099/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187126499077/2500000000000 : ℚ),(748505996309/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1118669319889/10000000000000 : ℚ),(111866931989/1000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-72935591561/50000000000000 : ℚ), (-11/5 : ℚ), (-48056081047/2500000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (130570010041/6250000000000 : ℚ), (16/5 : ℚ), (768657091401/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(5542644377487/575000000000000 : ℚ), (-337789056207/22000000000000 : ℚ), (-10739515062257/34000000000000 : ℚ)]
          pairSlope := ![(-5462016746347/35937500000000 : ℚ), (1198814860467/5500000000000 : ℚ), (2483749664809/2656250000000 : ℚ)]
          pairLower := ![(-101/224 : ℚ), (1/14 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (13/28 : ℚ), (41/56 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87374692811/10000000000000 : ℚ),(21843673203/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(3264250251/500000000000 : ℚ),(65285005021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3843285457/100000000000 : ℚ),(384328545701/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(195422581573/2500000000000 : ℚ),(781690326293/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1843642281001/5000000000000 : ℚ),(3687284562003/10000000000000 : ℚ)⟩] }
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
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-933725176703/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (9073050716213/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2499153320509/415000000000000 : ℚ), (3821314724177/250000000000000 : ℚ), (-7736876012059/14600000000000 : ℚ)]
        pairSlope := ![(-5007262003457/12968750000000 : ℚ), (1153146441279/15625000000000 : ℚ), (30959934365437/22812500000000 : ℚ)]
        pairLower := ![(-4/7 : ℚ), (-1/7 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(-1/64 : ℚ), (17/56 : ℚ), (185/224 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66694655477/10000000000000 : ℚ),(33347327739/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412411396191/10000000000000 : ℚ),(12887856131/312500000000 : ℚ)⟩]
        lowerPowers := ![⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1477339165061/2500000000000 : ℚ),(1181871332049/2000000000000 : ℚ)⟩] }
      { offset := ![(-14150359602667/12500000000000 : ℚ), (-1439458432273/25000000000000 : ℚ), (-11/5 : ℚ), (-16158308371/2500000000000 : ℚ)]
        slope := ![(-12666056147839/6250000000000 : ℚ), (1634152366561/6250000000000 : ℚ), (16/5 : ℚ), (363331308103/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(-1945659893839/415000000000000 : ℚ), (131196039241/15625000000000 : ℚ), (-405944091098527/730000000000000 : ℚ)]
        pairSlope := ![(-3892697955783/12968750000000 : ℚ), (1404594732149/31250000000000 : ℚ), (379204554687/285156250000 : ℚ)]
        pairLower := ![(-4/7 : ℚ), (-1/7 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(-1/64 : ℚ), (17/56 : ℚ), (185/224 : ℚ)]
        anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(261719714957/10000000000000 : ℚ),(130859857479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29378742491/10000000000000 : ℚ),(7344685623/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(10213452291/125000000000 : ℚ),(817076183281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181665654051/10000000000000 : ℚ),(45416413513/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1668315728341/10000000000000 : ℚ),(834157864171/5000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(8302217/5000000000000 : ℚ),(3320887/2000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(27109772717/50000000000 : ℚ),(5421954543401/10000000000000 : ℚ)⟩] }
    )
    (.split 0 (1/2 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-5539281814147/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (28171604819589/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2145011557129/208750000000000 : ℚ), (0 : ℚ), (-18408580699039/15000000000000 : ℚ)]
            pairSlope := ![(-611387991513/6523437500000 : ℚ), (1132618110057/15625000000000 : ℚ), (33408580699039/15000000000000 : ℚ)]
            pairLower := ![(-4/13 : ℚ), (0 : ℚ), (10/13 : ℚ)]
            pairUpper := ![(3/32 : ℚ), (25/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395662986723/10000000000000 : ℚ),(98915746681/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1280527491799/10000000000000 : ℚ),(6402637459/50000000000 : ℚ)⟩]
            lowerPowers := ![⟨(391129666167/10000000000000 : ℚ),(48891208271/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(3236051743/200000000000 : ℚ),(161802587151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-80276115253441/50000000000000 : ℚ), (-46040025184271/50000000000000 : ℚ), (-11/5 : ℚ), (-2565603523447/50000000000000 : ℚ)]
            slope := ![(-16105552903509/6250000000000 : ℚ), (10989507176849/6250000000000 : ℚ), (16/5 : ℚ), (1509698889781/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(9631998578213/1670000000000000 : ℚ), (0 : ℚ), (-43853249700893/30000000000000 : ℚ)]
            pairSlope := ![(-2924970757813/52187500000000 : ℚ), (57677761281/1562500000000 : ℚ), (73853249700893/30000000000000 : ℚ)]
            pairLower := ![(-4/13 : ℚ), (0 : ℚ), (10/13 : ℚ)]
            pairUpper := ![(3/32 : ℚ), (25/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩, ⟨(1046364208733/2500000000000 : ℚ),(4185456834933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58309170987/2500000000000 : ℚ),(233236683949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4026388225877/5000000000000 : ℚ),(1610555290351/2000000000000 : ℚ)⟩, ⟨(686844198553/1250000000000 : ℚ),(219790143537/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75484944489/1000000000000 : ℚ),(754849444891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(115065001961/5000000000000 : ℚ),(230130003923/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(82396801829/10000000000000 : ℚ),(8239680183/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-9606643939891/16000000000000 : ℚ), (-7/4 : ℚ), (-7484858504211/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (111372208047441/80000000000000 : ℚ), (11/4 : ℚ), (34119565435549/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(1585074490601/410000000000000 : ℚ), (-6902160501847/470000000000000 : ℚ), (-663740402038877/592500000000000 : ℚ)]
              pairSlope := ![(-1104471659941/35234375000000 : ℚ), (2534010967789/14687500000000 : ℚ), (77014751706347/37031250000000 : ℚ)]
              pairLower := ![(-77/416 : ℚ), (3/32 : ℚ), (329/416 : ℚ)]
              pairUpper := ![(11/128 : ℚ), (17/56 : ℚ), (409/448 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534632750299/10000000000000 : ℚ),(5346327503/100000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1012474618613/2000000000000 : ℚ),(2531186546533/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550889337979/10000000000000 : ℚ),(77544466899/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(24170344679/2500000000000 : ℚ),(96681378717/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(5245441647761/10000000000000 : ℚ),(2622720823881/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1946097376553/2500000000000 : ℚ),(7784389506213/10000000000000 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-3959981366463/6250000000000 : ℚ), (-11/5 : ℚ), (-728352938693/10000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (1699772981611/1250000000000 : ℚ), (16/5 : ℚ), (1920765926393/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(697100313317/410000000000000 : ℚ), (-4279654795087/470000000000000 : ℚ), (-9319643679413119/7110000000000000 : ℚ)]
              pairSlope := ![(-48892512383/3203125000000 : ℚ), (1506956900407/14687500000000 : ℚ), (31303370681219/13886718750000 : ℚ)]
              pairLower := ![(-77/416 : ℚ), (3/32 : ℚ), (329/416 : ℚ)]
              pairUpper := ![(11/128 : ℚ), (17/56 : ℚ), (409/448 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(575997289667/2000000000000 : ℚ),(179999153021/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165534758793/5000000000000 : ℚ),(331069517587/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(4249432454027/10000000000000 : ℚ),(1062358113507/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240095740799/2500000000000 : ℚ),(960382963197/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(5656941343/1250000000000 : ℚ),(9051106149/2000000000000 : ℚ)⟩, ⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(2359925101891/5000000000000 : ℚ),(4719850203783/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3884943343/10000000000000 : ℚ),(242808959/625000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(3735897439527/5000000000000 : ℚ),(1494358975811/2000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-102424816175651/80000000000000 : ℚ), (-7/4 : ℚ), (-11992002712561/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (180324027727789/80000000000000 : ℚ), (11/4 : ℚ), (46054523884809/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(1030116144973/278750000000000 : ℚ), (-6902160501847/470000000000000 : ℚ), (-3409780922719/2265625000000 : ℚ)]
              pairSlope := ![(1174816231849/34843750000000 : ℚ), (2534010967789/14687500000000 : ℚ), (5675405922719/2265625000000 : ℚ)]
              pairLower := ![(-67/832 : ℚ), (3/32 : ℚ), (745/832 : ℚ)]
              pairUpper := ![(3/16 : ℚ), (17/56 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(214142905581/2500000000000 : ℚ),(34262864893/400000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(8196546714899/10000000000000 : ℚ),(81965467149/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2093387449309/10000000000000 : ℚ),(209338744931/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(980317059/1000000000000 : ℚ),(9803170591/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(7380581881821/10000000000000 : ℚ),(3690290940911/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-76464640365121/50000000000000 : ℚ), (-11/5 : ℚ), (-6302570283017/50000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (15575848763451/6250000000000 : ℚ), (16/5 : ℚ), (2800534593099/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(1826085838953/1115000000000000 : ℚ), (-4279654795087/470000000000000 : ℚ), (-25110874132811/13593750000000 : ℚ)]
              pairSlope := ![(572103454481/34843750000000 : ℚ), (1506956900407/14687500000000 : ℚ), (38704624132811/13593750000000 : ℚ)]
              pairLower := ![(-67/832 : ℚ), (3/32 : ℚ), (745/832 : ℚ)]
              pairUpper := ![(3/16 : ℚ), (17/56 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(3475665471141/5000000000000 : ℚ),(6951330942283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286480467409/5000000000000 : ℚ),(572960934819/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(311516975269/400000000000 : ℚ),(3893962190863/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1400267296549/10000000000000 : ℚ),(28005345931/200000000000 : ℚ)⟩]
              lowerPowers := ![⟨(788832387/2500000000000 : ℚ),(3155329549/10000000000000 : ℚ)⟩, ⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(877840152569/1250000000000 : ℚ),(7022721220553/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-401756835093/16000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (14773403599031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1387196167569/370000000000000 : ℚ), (1472372070173/530000000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
            pairSlope := ![(-17863867145579/115625000000000 : ℚ), (-227718085231/16562500000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
            pairLower := ![(-5/14 : ℚ), (-1/7 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(5/208 : ℚ), (3/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3587114599/250000000000 : ℚ),(143484583961/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67151834541/1000000000000 : ℚ),(671518345411/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(147317867121/2500000000000 : ℚ),(117854293697/2000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(352771377/10000000000000 : ℚ),(176385689/5000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-80276115253441/50000000000000 : ℚ), (-46040025184271/50000000000000 : ℚ), (-11/5 : ℚ), (-39405264301/2500000000000 : ℚ)]
            slope := ![(-16105552903509/6250000000000 : ℚ), (10989507176849/6250000000000 : ℚ), (16/5 : ℚ), (670616430833/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(1301091187193/555000000000000 : ℚ), (14477398271/13250000000000 : ℚ), (-879282702931/625000000000 : ℚ)]
            pairSlope := ![(-33733273679287/346875000000000 : ℚ), (-51181084129/8281250000000 : ℚ), (1504282702931/625000000000 : ℚ)]
            pairLower := ![(-5/14 : ℚ), (-1/7 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(5/208 : ℚ), (3/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩, ⟨(1046364208733/2500000000000 : ℚ),(4185456834933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71645935091/10000000000000 : ℚ),(17911483773/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4026388225877/5000000000000 : ℚ),(1610555290351/2000000000000 : ℚ)⟩, ⟨(686844198553/1250000000000 : ℚ),(219790143537/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41913526927/1250000000000 : ℚ),(335308215417/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(370761217573/10000000000000 : ℚ),(185380608787/5000000000000 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4118901/625000000000 : ℚ),(65902417/10000000000000 : ℚ)⟩, ⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-9606643939891/16000000000000 : ℚ), (-7/4 : ℚ), (-3401960825197/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (111372208047441/80000000000000 : ℚ), (11/4 : ℚ), (20657513064551/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(2531821529747/1170000000000000 : ℚ), (52837534447/31250000000000 : ℚ), (-1463235195649/1360000000000 : ℚ)]
              pairSlope := ![(-244689890249/3656250000000 : ℚ), (173470081127/3906250000000 : ℚ), (673678405869/332031250000 : ℚ)]
              pairLower := ![(-103/448 : ℚ), (-1/28 : ℚ), (99/128 : ℚ)]
              pairUpper := ![(1/32 : ℚ), (3/16 : ℚ), (29/32 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121498600899/5000000000000 : ℚ),(242997201799/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1012474618613/2000000000000 : ℚ),(2531186546533/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93897786657/1000000000000 : ℚ),(938977866571/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-3959981366463/6250000000000 : ℚ), (-11/5 : ℚ), (-1454854697007/50000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (1699772981611/1250000000000 : ℚ), (16/5 : ℚ), (1022141481801/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(427903820677/390000000000000 : ℚ), (96782887569/125000000000000 : ℚ), (-212662876789249/170000000000000 : ℚ)]
              pairSlope := ![(-1648253488/47607421875 : ℚ), (20531591969/976562500000 : ℚ), (116112401379/53125000000 : ℚ)]
              pairLower := ![(-103/448 : ℚ), (-1/28 : ℚ), (99/128 : ℚ)]
              pairUpper := ![(1/32 : ℚ), (3/16 : ℚ), (29/32 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(575997289667/2000000000000 : ℚ),(179999153021/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33064879477/2500000000000 : ℚ),(132259517909/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(4249432454027/10000000000000 : ℚ),(1062358113507/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5110707409/100000000000 : ℚ),(511070740901/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(233934513/10000000000000 : ℚ),(116967257/5000000000000 : ℚ)⟩, ⟨(4395018624927/10000000000000 : ℚ),(137344332029/312500000000 : ℚ)⟩]
              upperPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-102424816175651/80000000000000 : ℚ), (-7/4 : ℚ), (-6270903790673/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (180324027727789/80000000000000 : ℚ), (11/4 : ℚ), (30485740309871/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(393105184447/110000000000000 : ℚ), (52837534447/31250000000000 : ℚ), (-6729780333/4531250000 : ℚ)]
              pairSlope := ![(-993203313/429687500000 : ℚ), (173470081127/3906250000000 : ℚ), (11261030333/4531250000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (-1/28 : ℚ), (227/256 : ℚ)]
              pairUpper := ![(1/8 : ℚ), (3/16 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111980424833/2500000000000 : ℚ),(447921699333/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(8196546714899/10000000000000 : ℚ),(81965467149/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138571546863/1000000000000 : ℚ),(1385715468631/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩]
              upperPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-7646660796627/10000000000000 : ℚ), (-76464640365121/50000000000000 : ℚ), (-11/5 : ℚ), (-2964028696549/50000000000000 : ℚ)]
              slope := ![(-9671665829721/6250000000000 : ℚ), (15575848763451/6250000000000 : ℚ), (16/5 : ℚ), (1667215262431/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(78228772563/55000000000000 : ℚ), (96782887569/125000000000000 : ℚ), (-2060828470483/1132812500000 : ℚ)]
              pairSlope := ![(-114949463/107421875000 : ℚ), (20531591969/976562500000 : ℚ), (3193640970483/1132812500000 : ℚ)]
              pairLower := ![(-17/128 : ℚ), (-1/28 : ℚ), (227/256 : ℚ)]
              pairUpper := ![(1/8 : ℚ), (3/16 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(3475665471141/5000000000000 : ℚ),(6951330942283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26945715423/1000000000000 : ℚ),(269457154231/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(311516975269/400000000000 : ℚ),(3893962190863/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166721526243/2000000000000 : ℚ),(52100476951/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(233934513/10000000000000 : ℚ),(116967257/5000000000000 : ℚ)⟩, ⟨(1701589757379/2500000000000 : ℚ),(6806359029517/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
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
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-4732599854791/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (25486711017471/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(2600465960897/282500000000000 : ℚ), (-2724173183241/175000000000000 : ℚ), (-387767602414177/565000000000000 : ℚ)]
        pairSlope := ![(-638836863133/8828125000000 : ℚ), (711884118839/3125000000000 : ℚ), (27499777482723/17656250000000 : ℚ)]
        pairLower := ![(-31/112 : ℚ), (1/14 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(13/128 : ℚ), (43/112 : ℚ), (379/448 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338042846769/10000000000000 : ℚ),(33804284677/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115848686443/1000000000000 : ℚ),(1158486864431/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(1578277254157/2500000000000 : ℚ),(6313109016629/10000000000000 : ℚ)⟩] }
      { offset := ![(-14532800204161/50000000000000 : ℚ), (-35789826571/250000000000 : ℚ), (-11/5 : ℚ), (-106812167051/2500000000000 : ℚ)]
        slope := ![(-4973792583237/6250000000000 : ℚ), (3056612377701/6250000000000 : ℚ), (16/5 : ℚ), (266217984811/1250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(16568912447123/3390000000000000 : ℚ), (-729201699269/70000000000000 : ℚ), (-842756358011529/1130000000000000 : ℚ)]
        pairSlope := ![(-550814235601/13242187500000 : ℚ), (93031253743/625000000000 : ℚ), (13893018470373/8828125000000 : ℚ)]
        pairLower := ![(-31/112 : ℚ), (1/14 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(13/128 : ℚ), (43/112 : ℚ), (379/448 : ℚ)]
        anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(650724119471/10000000000000 : ℚ),(40670257467/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194203940091/10000000000000 : ℚ),(48550985023/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(30566123777/200000000000 : ℚ),(1528306188851/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(665544962027/10000000000000 : ℚ),(166386240507/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(10250375263/625000000000 : ℚ),(164006004209/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(942978078481/5000000000000 : ℚ),(1885956156963/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(146384750141/250000000000 : ℚ),(5855390005641/10000000000000 : ℚ)⟩] }
    )
    (.split 0 (1/2 : ℚ)
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-12229604012609/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (9326625565191/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(8622689612441/1350000000000000 : ℚ), (-8922420898019/82000000000000 : ℚ), (-398315463814391/480000000000000 : ℚ)]
          pairSlope := ![(430006943353/10546875000000 : ℚ), (63486010777/128125000000 : ℚ), (52070413771649/30000000000000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (9/32 : ℚ), (139/208 : ℚ)]
          pairUpper := ![(7/32 : ℚ), (13/28 : ℚ), (97/112 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2074857147/1000000000000 : ℚ),(20748571471/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(3300779622871/10000000000000 : ℚ),(412597452859/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(1346798743541/2000000000000 : ℚ),(3366996858853/5000000000000 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-11673382150581/50000000000000 : ℚ), (-11/5 : ℚ), (-1612028351441/12500000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (855658076033/1250000000000 : ℚ), (16/5 : ℚ), (2844837624939/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(680924735341/225000000000000 : ℚ), (-18064708767489/205000000000000 : ℚ), (-2669804524738481/2880000000000000 : ℚ)]
          pairSlope := ![(301983251479/14062500000000 : ℚ), (2400384378357/6406250000000 : ℚ), (323853266620247/180000000000000 : ℚ)]
          pairLower := ![(-11/104 : ℚ), (9/32 : ℚ), (139/208 : ℚ)]
          pairUpper := ![(7/32 : ℚ), (13/28 : ℚ), (97/112 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(530608279571/5000000000000 : ℚ),(1061216559143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117238425559/2000000000000 : ℚ),(146548031949/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(1069572595041/5000000000000 : ℚ),(2139145190083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1422418812469/10000000000000 : ℚ),(142241881247/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7550051373/10000000000000 : ℚ),(3775025687/5000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(2753243920569/10000000000000 : ℚ),(275324392057/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(3156035513143/5000000000000 : ℚ),(6312071026287/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-7496526247291/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (6830680444049/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3627143437987/606000000000000 : ℚ), (-2449671383623/55000000000000 : ℚ), (-690322771270359/895000000000000 : ℚ)]
          pairSlope := ![(865899234473/47343750000000 : ℚ), (2052013520851/6875000000000 : ℚ), (46504375925033/27968750000000 : ℚ)]
          pairLower := ![(-29/224 : ℚ), (5/28 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(19/104 : ℚ), (3/8 : ℚ), (89/104 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(535466160519/10000000000000 : ℚ),(13386654013/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1552427373647/10000000000000 : ℚ),(97026710853/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11658447801/1250000000000 : ℚ),(93267582409/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1303199278521/2000000000000 : ℚ),(3257998196303/5000000000000 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-11673382150581/50000000000000 : ℚ), (-11/5 : ℚ), (-1824185721109/25000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (855658076033/1250000000000 : ℚ), (16/5 : ℚ), (1923160896129/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(751009441513/284062500000000 : ℚ), (-3486849503869/110000000000000 : ℚ), (-762754866077041/895000000000000 : ℚ)]
          pairSlope := ![(2637575176327/284062500000000 : ℚ), (2751457300011/13750000000000 : ℚ), (47707851824529/27968750000000 : ℚ)]
          pairLower := ![(-29/224 : ℚ), (5/28 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(19/104 : ℚ), (3/8 : ℚ), (89/104 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(530608279571/5000000000000 : ℚ),(1061216559143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331670131109/10000000000000 : ℚ),(33167013111/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(1069572595041/5000000000000 : ℚ),(2139145190083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15024694501/156250000000 : ℚ),(192316089613/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7208583591/5000000000000 : ℚ),(14417167183/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(601274012083/2500000000000 : ℚ),(2405096048333/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(43401509779/10000000000000 : ℚ),(2170075489/500000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1214986160813/2000000000000 : ℚ),(3037465402033/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell0110Data) spanValid reserveBounds (by decide +kernel)

private def cell0111LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-7/16 : ℚ)
private def cell0111RightLower : Fin 4 → ℚ := Function.update cell011RightLower 2 (-7/16 : ℚ)

private def cell01110Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-12567246386699/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (47448368740223/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(148888051801/50000000000000 : ℚ), (-2158027099541/44000000000000 : ℚ), (-233594898711529/198000000000000 : ℚ)]
          pairSlope := ![(7779624331/195312500000 : ℚ), (4331318598971/13750000000000 : ℚ), (519014564747/241699218750 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (3/16 : ℚ), (13/16 : ℚ)]
          pairUpper := ![(49/256 : ℚ), (43/112 : ℚ), (827/896 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(897660456191/10000000000000 : ℚ),(3506486157/39062500000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1078372016823/5000000000000 : ℚ),(2156744033647/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(20055483357/25000000000 : ℚ),(8022193342801/10000000000000 : ℚ)⟩] }
        { offset := ![(-14532800204161/50000000000000 : ℚ), (-18622414141203/25000000000000 : ℚ), (-11/5 : ℚ), (-3327866174769/25000000000000 : ℚ)]
          slope := ![(-4973792583237/6250000000000 : ℚ), (1899810917119/1250000000000 : ℚ), (16/5 : ℚ), (2907499648443/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(109348921217/81250000000000 : ℚ), (-3892702634421/110000000000000 : ℚ), (-68895370972441/49500000000000 : ℚ)]
          pairSlope := ![(48977943191/2539062500000 : ℚ), (1470499599289/6875000000000 : ℚ), (3629462240663/1546875000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (3/16 : ℚ), (13/16 : ℚ)]
          pairUpper := ![(49/256 : ℚ), (43/112 : ℚ), (827/896 : ℚ)]
          anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(3385893480217/10000000000000 : ℚ),(1692946740109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605066577229/10000000000000 : ℚ),(60506657723/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(4749527292797/10000000000000 : ℚ),(2374763646399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1453749824221/10000000000000 : ℚ),(726874912111/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(25190081431/5000000000000 : ℚ),(50380162863/10000000000000 : ℚ)⟩, ⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(241814323097/312500000000 : ℚ),(1547611667821/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-17930522123343/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (59490250720791/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-18685171201/5000000000000 : ℚ), (-2158027099541/44000000000000 : ℚ), (-1434124654877/937500000000 : ℚ)]
          pairSlope := ![(38096176823/312500000000 : ℚ), (4331318598971/13750000000000 : ℚ), (2371624654877/937500000000 : ℚ)]
          pairLower := ![(1/32 : ℚ), (3/16 : ℚ), (29/32 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (43/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1280751580237/10000000000000 : ℚ),(640375790119/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270410230549/1000000000000 : ℚ),(2704102305491/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14532800204161/50000000000000 : ℚ), (-79723798222131/50000000000000 : ℚ), (-11/5 : ℚ), (-5032414346491/25000000000000 : ℚ)]
          slope := ![(-4973792583237/6250000000000 : ℚ), (3205857819731/1250000000000 : ℚ), (16/5 : ℚ), (3863686815969/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-171248691309/80000000000000 : ℚ), (-3892702634421/110000000000000 : ℚ), (-588223780199/312500000000 : ℚ)]
          pairSlope := ![(172469394437/2500000000000 : ℚ), (1470499599289/6875000000000 : ℚ), (900723780199/312500000000 : ℚ)]
          pairLower := ![(1/32 : ℚ), (3/16 : ℚ), (29/32 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (43/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(226488063131/312500000000 : ℚ),(7247618020193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914984426633/10000000000000 : ℚ),(457492213317/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(8014644549327/10000000000000 : ℚ),(500915284333/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120740212999/625000000000 : ℚ),(386368681597/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 0 (3/4 : ℚ)
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-8354795474729/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (36592431848137/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(13741632435881/5650000000000000 : ℚ), (-205634897941/10625000000000 : ℚ), (-3844916867558581/3330000000000000 : ℚ)]
            pairSlope := ![(358878741897/22070312500000 : ℚ), (942619733349/5312500000000 : ℚ), (6172660325429/2913750000000 : ℚ)]
            pairLower := ![(-1/12 : ℚ), (29/224 : ℚ), (161/200 : ℚ)]
            pairUpper := ![(119/832 : ℚ), (9/32 : ℚ), (763/832 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74596388167/1250000000000 : ℚ),(596771105337/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1663292356733/10000000000000 : ℚ),(831646178367/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(2753649597351/5000000000000 : ℚ),(5507299194703/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1486842677/312500000000 : ℚ),(9515793133/2000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(7881399319867/10000000000000 : ℚ),(1970349829967/2500000000000 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-18622414141203/25000000000000 : ℚ), (-11/5 : ℚ), (-4138834973127/50000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (1899810917119/1250000000000 : ℚ), (16/5 : ℚ), (2097375668067/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(5381816477759/5650000000000000 : ℚ), (-4097755954983/340000000000000 : ℚ), (-20361453177973/15000000000000 : ℚ)]
            pairSlope := ![(19878880281/2758789062500 : ℚ), (221486741203/2125000000000 : ℚ), (75690621071/32812500000 : ℚ)]
            pairLower := ![(-1/12 : ℚ), (29/224 : ℚ), (161/200 : ℚ)]
            pairUpper := ![(119/832 : ℚ), (9/32 : ℚ), (763/832 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(3385893480217/10000000000000 : ℚ),(1692946740109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94064431207/2500000000000 : ℚ),(376257724829/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(4749527292797/10000000000000 : ℚ),(2374763646399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1048687834033/10000000000000 : ℚ),(524343917017/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1760313489/5000000000000 : ℚ),(3520626979/10000000000000 : ℚ)⟩, ⟨(7208583591/5000000000000 : ℚ),(14417167183/10000000000000 : ℚ)⟩, ⟨(4995130250769/10000000000000 : ℚ),(499513025077/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9915751553/5000000000000 : ℚ),(19831503107/10000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(7580256078117/10000000000000 : ℚ),(3790128039059/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-1225220448891/16000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (30035873457513/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5488925689109/2260000000000000 : ℚ), (-2445028693929/355000000000000 : ℚ), (-973797311523/859375000000 : ℚ)]
            pairSlope := ![(14206878693/2825000000000 : ℚ), (589592487673/5546875000000 : ℚ), (143968376619/68750000000 : ℚ)]
            pairLower := ![(-23/224 : ℚ), (1/14 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(35/288 : ℚ), (103/448 : ℚ), (731/800 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87515746349/2000000000000 : ℚ),(218789365873/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1365266975341/10000000000000 : ℚ),(682633487671/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19123593283/10000000000000 : ℚ),(4780898321/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(7803246431093/10000000000000 : ℚ),(3901623215547/5000000000000 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-18622414141203/25000000000000 : ℚ), (-11/5 : ℚ), (-721134507997/12500000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (1899810917119/1250000000000 : ℚ), (16/5 : ℚ), (1636345324217/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(1029930581573/1130000000000000 : ℚ), (-2676848641229/710000000000000 : ℚ), (-73052293786293/55000000000000 : ℚ)]
            pairSlope := ![(4831827903/2207031250000 : ℚ), (309474561977/5546875000000 : ℚ), (1328639844319/584375000000 : ℚ)]
            pairLower := ![(-23/224 : ℚ), (1/14 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(35/288 : ℚ), (103/448 : ℚ), (731/800 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(3385893480217/10000000000000 : ℚ),(1692946740109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262230730179/10000000000000 : ℚ),(13111536509/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(4749527292797/10000000000000 : ℚ),(2374763646399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(204543165527/2500000000000 : ℚ),(818172662109/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1716624969/2500000000000 : ℚ),(6866499877/10000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(4835580825023/10000000000000 : ℚ),(75555950391/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(588751173/500000000000 : ℚ),(11775023461/10000000000000 : ℚ)⟩, ⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(7492860513661/10000000000000 : ℚ),(3746430256831/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (3/4 : ℚ)
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-12567246386699/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (47448368740223/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2170488513339/4100000000000000 : ℚ), (-205634897941/10625000000000 : ℚ), (-247186055709/162500000000 : ℚ)]
            pairSlope := ![(19577205073881/256250000000000 : ℚ), (942619733349/5312500000000 : ℚ), (409686055709/162500000000 : ℚ)]
            pairLower := ![(1/144 : ℚ), (29/224 : ℚ), (361/400 : ℚ)]
            pairUpper := ![(47/208 : ℚ), (9/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(897660456191/10000000000000 : ℚ),(3506486157/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1078372016823/5000000000000 : ℚ),(2156744033647/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(1508376733149/2000000000000 : ℚ),(3770941832873/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-79723798222131/50000000000000 : ℚ), (-11/5 : ℚ), (-3327866174769/25000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (3205857819731/1250000000000 : ℚ), (16/5 : ℚ), (2907499648443/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1113395248259/4100000000000000 : ℚ), (-4097755954983/340000000000000 : ℚ), (-607788512563/325000000000 : ℚ)]
            pairSlope := ![(10025130922911/256250000000000 : ℚ), (221486741203/2125000000000 : ℚ), (932788512563/325000000000 : ℚ)]
            pairLower := ![(1/144 : ℚ), (29/224 : ℚ), (361/400 : ℚ)]
            pairUpper := ![(47/208 : ℚ), (9/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(226488063131/312500000000 : ℚ),(7247618020193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605066577229/10000000000000 : ℚ),(60506657723/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(8014644549327/10000000000000 : ℚ),(500915284333/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1453749824221/10000000000000 : ℚ),(726874912111/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1239481/10000000000000 : ℚ),(619741/5000000000000 : ℚ)⟩, ⟨(7208583591/5000000000000 : ℚ),(14417167183/10000000000000 : ℚ)⟩, ⟨(720163446231/1000000000000 : ℚ),(7201634462311/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21421529791/2500000000000 : ℚ),(17137223833/2000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (-17/32 : ℚ)
          (.cell
            { offset := ![(-31023289702549/80000000000000 : ℚ), (-105222310213703/80000000000000 : ℚ), (-7/4 : ℚ), (-8361050553601/80000000000000 : ℚ)]
              slope := ![(-84325853091051/80000000000000 : ℚ), (183442826535683/80000000000000 : ℚ), (11/4 : ℚ), (7321972667493/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(61396617681/118750000000000 : ℚ), (-456806736323/97000000000000 : ℚ), (-307096713647/203125000000 : ℚ)]
              pairSlope := ![(480922827813/14843750000000 : ℚ), (287210681849/3789062500000 : ℚ), (510221713647/203125000000 : ℚ)]
              pairLower := ![(-1/64 : ℚ), (1/14 : ℚ), (115/128 : ℚ)]
              pairUpper := ![(43/288 : ℚ), (23/128 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩, ⟨(7515879300977/10000000000000 : ℚ),(3757939650489/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149304474171/2500000000000 : ℚ),(119443579337/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(47912416529/125000000000 : ℚ),(3832993322321/10000000000000 : ℚ)⟩, ⟨(2084577574269/2500000000000 : ℚ),(8338310297077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1664084697157/10000000000000 : ℚ),(832042348579/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(53543765689/10000000000000 : ℚ),(5354376569/1000000000000 : ℚ)⟩, ⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-19048565930567/50000000000000 : ℚ), (-78900229633387/50000000000000 : ℚ), (-11/5 : ℚ), (-2071220458487/25000000000000 : ℚ)]
              slope := ![(-5990703781599/6250000000000 : ℚ), (3183052699481/1250000000000 : ℚ), (16/5 : ℚ), (2098631786749/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(206207070337/950000000000000 : ℚ), (-2288018041771/970000000000000 : ℚ), (-36268524397/19531250000 : ℚ)]
              pairSlope := ![(51157412253/3710937500000 : ℚ), (136529799749/3789062500000 : ℚ), (55799774397/19531250000 : ℚ)]
              pairLower := ![(-1/64 : ℚ), (1/14 : ℚ), (115/128 : ℚ)]
              pairUpper := ![(43/288 : ℚ), (23/128 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(432921952967/2500000000000 : ℚ),(1731687811869/10000000000000 : ℚ)⟩, ⟨(896593518561/1250000000000 : ℚ),(7172748148489/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75317107581/2000000000000 : ℚ),(188292768953/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2995351890799/10000000000000 : ℚ),(7488379727/25000000000 : ℚ)⟩, ⟨(3978815874351/5000000000000 : ℚ),(7957631748703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(524657946687/5000000000000 : ℚ),(8394527147/80000000000 : ℚ)⟩]
              lowerPowers := ![⟨(8302217/5000000000000 : ℚ),(3320887/2000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(1419682346271/2000000000000 : ℚ),(1774602932839/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(11376616051/5000000000000 : ℚ),(22753232103/10000000000000 : ℚ)⟩, ⟨(20579137869/5000000000000 : ℚ),(41158275739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.split 3 (15/16 : ℚ)
            (.cell
              { offset := ![(-19071188786339/80000000000000 : ℚ), (-92718100486491/80000000000000 : ℚ), (-7/4 : ℚ), (-10002332183463/80000000000000 : ℚ)]
                slope := ![(-61871506477297/80000000000000 : ℚ), (169253169739841/80000000000000 : ℚ), (11/4 : ℚ), (41032967209069/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-151932485661/70000000000000 : ℚ), (-6444948166773/470000000000000 : ℚ), (-4827762388643673/3365000000000000 : ℚ)]
                pairSlope := ![(746045031/13671875000 : ℚ), (199719535729/1468750000000 : ℚ), (1275080046959/525781250000 : ℚ)]
                pairLower := ![(11/256 : ℚ), (1/8 : ℚ), (463/512 : ℚ)]
                pairUpper := ![(31/192 : ℚ), (103/448 : ℚ), (1531/1600 : ℚ)]
                anchorPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(6622721463319/10000000000000 : ℚ),(165568036583/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(714452298817/10000000000000 : ℚ),(357226149409/5000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(2812341203513/10000000000000 : ℚ),(1406170601757/5000000000000 : ℚ)⟩, ⟨(1538665179453/2000000000000 : ℚ),(3846662948633/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1865134873139/10000000000000 : ℚ),(93256743657/500000000000 : ℚ)⟩]
                lowerPowers := ![⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(16599931189/2500000000000 : ℚ),(66399724757/10000000000000 : ℚ)⟩, ⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(8858329328181/10000000000000 : ℚ),(4429164664091/5000000000000 : ℚ)⟩] }
              { offset := ![(-1081369680603/5000000000000 : ℚ), (-6809954922037/5000000000000 : ℚ), (-11/5 : ℚ), (-318943891239/3125000000000 : ℚ)]
                slope := ![(-4059100267359/6250000000000 : ℚ), (14383321487473/6250000000000 : ℚ), (16/5 : ℚ), (96887684599/250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-912089926117/910000000000000 : ℚ), (-1872370117253/235000000000000 : ℚ), (-734523419457321/420625000000000 : ℚ)]
                pairSlope := ![(2160365061/88867187500 : ℚ), (108759343707/1468750000000 : ℚ), (1436718932087/525781250000 : ℚ)]
                pairLower := ![(11/256 : ℚ), (1/8 : ℚ), (463/512 : ℚ)]
                pairUpper := ![(31/192 : ℚ), (103/448 : ℚ), (1531/1600 : ℚ)]
                anchorPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(6190868110941/10000000000000 : ℚ),(3095434055471/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92783677451/2000000000000 : ℚ),(57989798407/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(2029550133679/10000000000000 : ℚ),(25369376671/125000000000 : ℚ)⟩, ⟨(898957592967/1250000000000 : ℚ),(7191660743737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1211096057487/10000000000000 : ℚ),(75693503593/625000000000 : ℚ)⟩]
                lowerPowers := ![⟨(52844369/1250000000000 : ℚ),(422754953/10000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(226488063131/312500000000 : ℚ),(7247618020193/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(913363201/312500000000 : ℚ),(29227622433/10000000000000 : ℚ)⟩, ⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(8684336952279/10000000000000 : ℚ),(217108423807/250000000000 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-19071188786339/80000000000000 : ℚ), (-122857545877119/80000000000000 : ℚ), (-7/4 : ℚ), (-12130242908123/80000000000000 : ℚ)]
                slope := ![(-61871506477297/80000000000000 : ℚ), (202452987602899/80000000000000 : ℚ), (11/4 : ℚ), (46391666621487/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-36973903862131/5410000000000000 : ℚ), (-6444948166773/470000000000000 : ℚ), (-391482913253/239257812500 : ℚ)]
                pairSlope := ![(998302398633/10566406250000 : ℚ), (199719535729/1468750000000 : ℚ), (630740725753/239257812500 : ℚ)]
                pairLower := ![(43/512 : ℚ), (1/8 : ℚ), (975/1024 : ℚ)]
                pairUpper := ![(29/144 : ℚ), (103/448 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(8775538991221/10000000000000 : ℚ),(4387769495611/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(866445922007/10000000000000 : ℚ),(108305740251/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(2812341203513/10000000000000 : ℚ),(1406170601757/5000000000000 : ℚ)⟩, ⟨(2300602131851/2500000000000 : ℚ),(1840481705481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1054356059579/5000000000000 : ℚ),(2108712119159/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(11003880367/10000000000000 : ℚ),(687742523/625000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(8738518548493/10000000000000 : ℚ),(4369259274247/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(7620398069/625000000000 : ℚ),(24385273821/2000000000000 : ℚ)⟩, ⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-1081369680603/5000000000000 : ℚ), (-18897920252371/10000000000000 : ℚ), (-11/5 : ℚ), (-255487710279/2000000000000 : ℚ)]
                slope := ![(-4059100267359/6250000000000 : ℚ), (18015612659709/6250000000000 : ℚ), (16/5 : ℚ), (2826331932427/6250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-489803049969/135250000000000 : ℚ), (-1872370117253/235000000000000 : ℚ), (-121709176692/59814453125 : ℚ)]
                pairSlope := ![(501042050181/10566406250000 : ℚ), (108759343707/1468750000000 : ℚ), (181523629817/59814453125 : ℚ)]
                pairLower := ![(43/512 : ℚ), (1/8 : ℚ), (975/1024 : ℚ)]
                pairUpper := ![(29/144 : ℚ), (103/448 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(2147490937769/2500000000000 : ℚ),(8589963751077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145163471749/2500000000000 : ℚ),(580653886997/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(2029550133679/10000000000000 : ℚ),(25369376671/125000000000 : ℚ)⟩, ⟨(4503903164927/5000000000000 : ℚ),(1801561265971/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1413165966213/10000000000000 : ℚ),(706582983107/5000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(1804700701/5000000000000 : ℚ),(3609401403/10000000000000 : ℚ)⟩, ⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(8547810961463/10000000000000 : ℚ),(1068476370183/1250000000000 : ℚ)⟩]
                upperPowers := ![⟨(59280740311/10000000000000 : ℚ),(7410092539/1250000000000 : ℚ)⟩, ⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
        )
      )
    )
  )
private theorem cell01110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cell0111LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell01110Data) spanValid reserveBounds (by decide +kernel)

private def cell01111Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-19432856087607/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (62615621880691/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-665627003769/78800000000000 : ℚ), (-8922420898019/82000000000000 : ℚ), (-893611479193273/720000000000000 : ℚ)]
          pairSlope := ![(4551102196303/30781250000000 : ℚ), (63486010777/128125000000 : ℚ), (49859442030671/22500000000000 : ℚ)]
          pairLower := ![(25/416 : ℚ), (9/32 : ℚ), (347/416 : ℚ)]
          pairUpper := ![(19/64 : ℚ), (13/28 : ℚ), (209/224 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1388061149113/10000000000000 : ℚ),(694030574557/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142308231547/500000000000 : ℚ),(2846164630941/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(273973389/625000000000 : ℚ),(175342969/400000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(6072945678557/10000000000000 : ℚ),(3036472839279/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(8264569504081/10000000000000 : ℚ),(4132284752041/5000000000000 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-21723754744201/25000000000000 : ℚ), (-11/5 : ℚ), (-11052693975991/50000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (10560230172349/6250000000000 : ℚ), (16/5 : ℚ), (4120565999707/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-398235186331/78800000000000 : ℚ), (-18064708767489/205000000000000 : ℚ), (-4251107618569469/2880000000000000 : ℚ)]
          pairSlope := ![(106075162011/1231250000000 : ℚ), (2400384378357/6406250000000 : ℚ), (219652980237691/90000000000000 : ℚ)]
          pairLower := ![(25/416 : ℚ), (9/32 : ℚ), (347/416 : ℚ)]
          pairUpper := ![(19/64 : ℚ), (13/28 : ℚ), (209/224 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(3949773589853/10000000000000 : ℚ),(1974886794927/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251197590363/2500000000000 : ℚ),(1004790361453/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(2640057543087/5000000000000 : ℚ),(211204603447/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2060282999853/10000000000000 : ℚ),(1030141499927/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(618414087/5000000000000 : ℚ),(49473127/400000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(2798502283797/5000000000000 : ℚ),(1119400913519/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(205227524349/10000000000000 : ℚ),(4104550487/200000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1602154716239/2000000000000 : ℚ),(2002693395299/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-25466546333841/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (14874523095883/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3267385701923/96500000000000 : ℚ), (-8922420898019/82000000000000 : ℚ), (-4190139710429/2695312500000 : ℚ)]
          pairSlope := ![(1628396482947/6031250000000 : ℚ), (63486010777/128125000000 : ℚ), (6885452210429/2695312500000 : ℚ)]
          pairLower := ![(119/832 : ℚ), (9/32 : ℚ), (763/832 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (13/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(454759755961/2500000000000 : ℚ),(363807804769/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1690286715441/5000000000000 : ℚ),(3380573430883/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486842677/312500000000 : ℚ),(9515793133/2000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(7881399319867/10000000000000 : ℚ),(1970349829967/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-83077210692847/50000000000000 : ℚ), (-11/5 : ℚ), (-7569861690967/25000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (16489835966167/6250000000000 : ℚ), (16/5 : ℚ), (5115682805837/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-11347123783643/482500000000000 : ℚ), (-18064708767489/205000000000000 : ℚ), (-3445903497411/1796875000000 : ℚ)]
          pairSlope := ![(5376535109621/30156250000000 : ℚ), (2400384378357/6406250000000 : ℚ), (5242778497411/1796875000000 : ℚ)]
          pairLower := ![(119/832 : ℚ), (9/32 : ℚ), (763/832 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (13/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1888118424837/2500000000000 : ℚ),(7552473699349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(275267697853/2000000000000 : ℚ),(688169244633/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(8244917983083/10000000000000 : ℚ),(2061229495771/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1278920701459/5000000000000 : ℚ),(2557841402919/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9915751553/5000000000000 : ℚ),(19831503107/10000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(7580256078117/10000000000000 : ℚ),(3790128039059/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-12927267184059/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (48308916979961/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5457206123129/2235000000000000 : ℚ), (-2449671383623/55000000000000 : ℚ), (-538794652990153/447500000000000 : ℚ)]
          pairSlope := ![(7051907285969/69843750000000 : ℚ), (2052013520851/6875000000000 : ℚ), (7603368711549/3496093750000 : ℚ)]
          pairLower := ![(11/448 : ℚ), (5/28 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(53/208 : ℚ), (3/8 : ℚ), (193/208 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(923376227431/10000000000000 : ℚ),(115422028429/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87834394509/400000000000 : ℚ),(1097929931363/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(93487889/2500000000000 : ℚ),(373951557/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(232854411533/10000000000000 : ℚ),(116427205767/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(8139700561683/10000000000000 : ℚ),(2034925140421/2500000000000 : ℚ)⟩] }
        { offset := ![(-360885428643/5000000000000 : ℚ), (-21723754744201/25000000000000 : ℚ), (-11/5 : ℚ), (-3439059659061/25000000000000 : ℚ)]
          slope := ![(-1908815490337/6250000000000 : ℚ), (10560230172349/6250000000000 : ℚ), (16/5 : ℚ), (2973945100597/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-3727708231/2793750000000 : ℚ), (-3486849503869/110000000000000 : ℚ), (-2550863901332879/1790000000000000 : ℚ)]
          pairSlope := ![(1907773501543/34921875000000 : ℚ), (2751457300011/13750000000000 : ℚ), (33338713134233/13984375000000 : ℚ)]
          pairLower := ![(11/448 : ℚ), (5/28 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(53/208 : ℚ), (3/8 : ℚ), (193/208 : ℚ)]
          anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(3949773589853/10000000000000 : ℚ),(1974886794927/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(625283574373/10000000000000 : ℚ),(312641787187/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(2640057543087/5000000000000 : ℚ),(211204603447/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(743486275149/5000000000000 : ℚ),(1486972550299/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70528873/10000000000000 : ℚ),(35264437/5000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(5305592054533/10000000000000 : ℚ),(2652796027267/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(125857792711/10000000000000 : ℚ),(15732224089/1250000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(3935054224737/5000000000000 : ℚ),(314804337979/400000000000 : ℚ)⟩] }
      )
      (.split 0 (3/4 : ℚ)
        (.cell
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-19432856087607/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (62615621880691/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-173042107829389/7690000000000000 : ℚ), (-9981364857293/162500000000000 : ℚ), (-667126784453/431250000000 : ℚ)]
            pairSlope := ![(50507706133989/240312500000000 : ℚ), (872166711157/2539062500000 : ℚ), (1098376784453/431250000000 : ℚ)]
            pairLower := ![(35/288 : ℚ), (103/448 : ℚ), (731/800 : ℚ)]
            pairUpper := ![(17/52 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1388061149113/10000000000000 : ℚ),(694030574557/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142308231547/500000000000 : ℚ),(2846164630941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(35100865491/2000000000000 : ℚ),(5484510233/312500000000 : ℚ)⟩, ⟨(7803246431093/10000000000000 : ℚ),(3901623215547/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-360885428643/5000000000000 : ℚ), (-83077210692847/50000000000000 : ℚ), (-11/5 : ℚ), (-11052693975991/50000000000000 : ℚ)]
            slope := ![(-1908815490337/6250000000000 : ℚ), (16489835966167/6250000000000 : ℚ), (16/5 : ℚ), (4120565999707/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-112714209409751/7690000000000000 : ℚ), (-7356351790519/162500000000000 : ℚ), (-822319743169/431250000000 : ℚ)]
            pairSlope := ![(7828020157581/60078125000000 : ℚ), (2399880433839/10156250000000 : ℚ), (1253569743169/431250000000 : ℚ)]
            pairLower := ![(35/288 : ℚ), (103/448 : ℚ), (731/800 : ℚ)]
            pairUpper := ![(17/52 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1888118424837/2500000000000 : ℚ),(7552473699349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251197590363/2500000000000 : ℚ),(1004790361453/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(8244917983083/10000000000000 : ℚ),(2061229495771/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2060282999853/10000000000000 : ℚ),(1030141499927/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(588751173/500000000000 : ℚ),(11775023461/10000000000000 : ℚ)⟩, ⟨(45285532473/5000000000000 : ℚ),(90571064947/10000000000000 : ℚ)⟩, ⟨(7492860513661/10000000000000 : ℚ),(3746430256831/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34924955529/1250000000000 : ℚ),(279399644233/10000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (-11/32 : ℚ)
          (.split 3 (15/16 : ℚ)
            (.cell
              { offset := ![(-10555240450479/80000000000000 : ℚ), (-95344675582629/80000000000000 : ℚ), (-7/4 : ℚ), (-2611127467191/16000000000000 : ℚ)]
                slope := ![(-8492444888147/16000000000000 : ℚ), (172288830634877/80000000000000 : ℚ), (11/4 : ℚ), (48613642403249/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-2117810689063/220000000000000 : ℚ), (-1882939857299/65000000000000 : ℚ), (-2303483341744157/1585000000000000 : ℚ)]
                pairSlope := ![(194313321693/1718750000000 : ℚ), (107288653871/507812500000 : ℚ), (1210975766711/495312500000 : ℚ)]
                pairLower := ![(13/128 : ℚ), (5/28 : ℚ), (233/256 : ℚ)]
                pairUpper := ![(83/384 : ℚ), (251/896 : ℚ), (3071/3200 : ℚ)]
                anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(3405166985093/5000000000000 : ℚ),(6810333970187/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186509104799/2000000000000 : ℚ),(233136380999/2500000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(7831310483403/10000000000000 : ℚ),(1957827620851/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2209711018329/10000000000000 : ℚ),(220971101833/1000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(18512450063/1250000000000 : ℚ),(29619920101/2000000000000 : ℚ)⟩, ⟨(60434607123/2000000000000 : ℚ),(9442907363/312500000000 : ℚ)⟩, ⟨(8930115065143/10000000000000 : ℚ),(1116264383143/1250000000000 : ℚ)⟩] }
              { offset := ![(-1358203373507/12500000000000 : ℚ), (-70349559121377/50000000000000 : ℚ), (-11/5 : ℚ), (-6957661235621/50000000000000 : ℚ)]
                slope := ![(-2528727735397/6250000000000 : ℚ), (14708375997199/6250000000000 : ℚ), (16/5 : ℚ), (2997547192271/6250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-2348710325847/440000000000000 : ℚ), (-17143526267499/910000000000000 : ℚ), (-280957297618643/158500000000000 : ℚ)]
                pairSlope := ![(203111745543/3437500000000 : ℚ), (8130856999/63476562500 : ℚ), (1367316449489/495312500000 : ℚ)]
                pairLower := ![(13/128 : ℚ), (5/28 : ℚ), (233/256 : ℚ)]
                pairUpper := ![(83/384 : ℚ), (251/896 : ℚ), (3071/3200 : ℚ)]
                anchorPowers := ![⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩, ⟨(3197707232789/5000000000000 : ℚ),(6395414465579/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316257328891/5000000000000 : ℚ),(632514657783/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(632181933849/5000000000000 : ℚ),(1264363867699/10000000000000 : ℚ)⟩, ⟨(7354187998599/10000000000000 : ℚ),(36770939993/50000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(299754719227/2000000000000 : ℚ),(187346699517/1250000000000 : ℚ)⟩]
                lowerPowers := ![⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(924870806743/1250000000000 : ℚ),(1479793290789/2000000000000 : ℚ)⟩]
                upperPowers := ![⟨(74334423503/10000000000000 : ℚ),(4645901469/625000000000 : ℚ)⟩, ⟨(85219755167/5000000000000 : ℚ),(34087902067/2000000000000 : ℚ)⟩, ⟨(8766282903433/10000000000000 : ℚ),(4383141451717/5000000000000 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-10555240450479/80000000000000 : ℚ), (-24779661046201/16000000000000 : ℚ), (-7/4 : ℚ), (-15395637578871/80000000000000 : ℚ)]
                slope := ![(-8492444888147/16000000000000 : ℚ), (203542698187389/80000000000000 : ℚ), (11/4 : ℚ), (53991021556439/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-167422684481923/9145000000000000 : ℚ), (-1882939857299/65000000000000 : ℚ), (-738122164847/449218750000 : ℚ)]
                pairSlope := ![(1453688474049/8930664062500 : ℚ), (107288653871/507812500000 : ℚ), (1187340914847/449218750000 : ℚ)]
                pairLower := ![(251/1792 : ℚ), (5/28 : ℚ), (489/512 : ℚ)]
                pairUpper := ![(73/288 : ℚ), (251/896 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(884987894507/1000000000000 : ℚ),(8849878945071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1099688398489/10000000000000 : ℚ),(109968839849/1000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(9251940826699/10000000000000 : ℚ),(92519408267/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1227068671737/5000000000000 : ℚ),(98165493739/400000000000 : ℚ)⟩]
                lowerPowers := ![⟨(44918290489/10000000000000 : ℚ),(4491829049/1000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(275395596411/312500000000 : ℚ),(8812659085153/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(229513652273/10000000000000 : ℚ),(114756826137/5000000000000 : ℚ)⟩, ⟨(60434607123/2000000000000 : ℚ),(9442907363/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-1358203373507/12500000000000 : ℚ), (-3816866975569/2000000000000 : ℚ), (-11/5 : ℚ), (-2107265164897/12500000000000 : ℚ)]
                slope := ![(-2528727735397/6250000000000 : ℚ), (18137601665887/6250000000000 : ℚ), (16/5 : ℚ), (684030876829/1250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-25468949291113/2286250000000000 : ℚ), (-17143526267499/910000000000000 : ℚ), (-459261008259/224609375000 : ℚ)]
                pairSlope := ![(6628361514579/71445312500000 : ℚ), (8130856999/63476562500 : ℚ), (683870383259/224609375000 : ℚ)]
                pairLower := ![(251/1792 : ℚ), (5/28 : ℚ), (489/512 : ℚ)]
                pairUpper := ![(73/288 : ℚ), (251/896 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(493892135819/10000000000000 : ℚ),(24694606791/500000000000 : ℚ)⟩, ⟨(4337348835873/5000000000000 : ℚ),(8674697671747/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(766278241779/10000000000000 : ℚ),(38313912089/500000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(632181933849/5000000000000 : ℚ),(1264363867699/10000000000000 : ℚ)⟩, ⟨(9068800832943/10000000000000 : ℚ),(566800052059/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213759649009/1250000000000 : ℚ),(1710077192073/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(9273513233/5000000000000 : ℚ),(18547026467/10000000000000 : ℚ)⟩, ⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(8632259233481/10000000000000 : ℚ),(4316129616741/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(123759113999/10000000000000 : ℚ),(61879557/5000000000 : ℚ)⟩, ⟨(85219755167/5000000000000 : ℚ),(34087902067/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
          (.cell
            { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-17879734012417/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (59382964445123/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-19174261898507/670000000000000 : ℚ), (-25891113987/500000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
              pairSlope := ![(573782335749/2617187500000 : ℚ), (187937159151/625000000000 : ℚ), (428686215373/167968750000 : ℚ)]
              pairLower := ![(41/256 : ℚ), (13/56 : ℚ), (469/512 : ℚ)]
              pairUpper := ![(11/36 : ℚ), (37/112 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319280964507/2500000000000 : ℚ),(1277123858029/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674806414149/2500000000000 : ℚ),(2699225656597/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(38370548471/1000000000000 : ℚ),(383705484711/10000000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1128751383929/25000000000000 : ℚ), (-41965231498579/25000000000000 : ℚ), (-11/5 : ℚ), (-10031662772403/50000000000000 : ℚ)]
              slope := ![(-1382585427197/6250000000000 : ℚ), (3321217046047/1250000000000 : ℚ), (16/5 : ℚ), (3854929234983/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-62995338889709/3350000000000000 : ℚ), (-1013761717259/27500000000000 : ℚ), (-1607682550651/839843750000 : ℚ)]
              pairSlope := ![(221146796223/1635742187500 : ℚ), (342098943137/1718750000000 : ℚ), (2447526300651/839843750000 : ℚ)]
              pairLower := ![(41/256 : ℚ), (13/56 : ℚ), (469/512 : ℚ)]
              pairUpper := ![(11/36 : ℚ), (37/112 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(205227524349/10000000000000 : ℚ),(4104550487/200000000000 : ℚ)⟩, ⟨(7630042090649/10000000000000 : ℚ),(152600841813/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28499041967/312500000000 : ℚ),(182393868589/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345646356799/5000000000000 : ℚ),(691292713599/10000000000000 : ℚ)⟩, ⟨(8303042615117/10000000000000 : ℚ),(4151521307559/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1927464617491/10000000000000 : ℚ),(481866154373/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1424001533/500000000000 : ℚ),(28480030661/10000000000000 : ℚ)⟩, ⟨(93415090947/10000000000000 : ℚ),(23353772737/2500000000000 : ℚ)⟩, ⟨(1888118424837/2500000000000 : ℚ),(7552473699349/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(56263740159/2500000000000 : ℚ),(225054960637/10000000000000 : ℚ)⟩, ⟨(288900201311/10000000000000 : ℚ),(9028131291/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell01111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0111RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell01111Data) spanValid reserveBounds (by decide +kernel)

private theorem cell0111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  covered_range_split 2 cell01110Proof cell01111Proof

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
      { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-6927207114237/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (32479212843231/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(4870040741741/290000000000000 : ℚ), (-40720736998971/290000000000000 : ℚ), (-37025368576117/111250000000000 : ℚ)]
        pairSlope := ![(-96132153923/4531250000000 : ℚ), (2732855222951/4531250000000 : ℚ), (29681561731423/27812500000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (2/7 : ℚ), (3/8 : ℚ)]
        pairUpper := ![(13/64 : ℚ), (61/112 : ℚ), (173/224 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247400254079/5000000000000 : ℚ),(494800508159/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147632785651/1000000000000 : ℚ),(1476327856511/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1228527102437/2500000000000 : ℚ),(4914108409749/10000000000000 : ℚ)⟩] }
      { offset := ![(-289478803193/50000000000000 : ℚ), (-86045336051/25000000000000 : ℚ), (-11/5 : ℚ), (-665601225559/10000000000000 : ℚ)]
        slope := ![(-336848061881/6250000000000 : ℚ), (9423574771/250000000000 : ℚ), (16/5 : ℚ), (1805402773283/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(502861150047/58000000000000 : ℚ), (-6941835816359/58000000000000 : ℚ), (-36562426175651/111250000000000 : ℚ)]
        pairSlope := ![(-898183199/70800781250 : ℚ), (8744303623377/18125000000000 : ℚ), (27589416641787/27812500000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (2/7 : ℚ), (3/8 : ℚ)]
        pairUpper := ![(13/64 : ℚ), (61/112 : ℚ), (173/224 : ℚ)]
        anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9454562863/312500000000 : ℚ),(302546011617/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(117794684637/10000000000000 : ℚ),(58897342319/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(902701386641/10000000000000 : ℚ),(451350693321/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(30465816011/5000000000000 : ℚ),(60931632023/10000000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(546844545183/1250000000000 : ℚ),(874951272293/2000000000000 : ℚ)⟩] }
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-11788475282581/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (45555573481099/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(813385850771/190000000000000 : ℚ), (-4200363992943/16250000000000 : ℚ), (-31859880909919/80000000000000 : ℚ)]
          pairSlope := ![(180153103313/2968750000000 : ℚ), (13859681243667/16250000000000 : ℚ), (557573698149/500000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/28 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(15/64 : ℚ), (5/8 : ℚ), (23/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421016974377/5000000000000 : ℚ),(168406789751/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32354810711/156250000000 : ℚ),(414141577101/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-133475495883/25000000000000 : ℚ), (-11/5 : ℚ), (-617827351199/5000000000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (2548790821/50000000000 : ℚ), (16/5 : ℚ), (2762445234591/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(50789121777/23750000000000 : ℚ), (-3910974742617/16250000000000 : ℚ), (-3177809746603/8000000000000 : ℚ)]
          pairSlope := ![(5932356257/185546875000 : ℚ), (6017858729561/8125000000000 : ℚ), (1295307320141/1250000000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (11/28 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(15/64 : ℚ), (5/8 : ℚ), (23/32 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(24268271977/10000000000000 : ℚ),(12134135989/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(561661228361/10000000000000 : ℚ),(280830614181/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(19912428289/1250000000000 : ℚ),(159299426313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(276244523459/2000000000000 : ℚ),(86326413581/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(96319919783/10000000000000 : ℚ),(12039989973/1250000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-18526384727533/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (12148166117747/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5881607016329/655000000000000 : ℚ), (-4200363992943/16250000000000 : ℚ), (-177943381383829/270000000000000 : ℚ)]
          pairSlope := ![(923361848143/5117187500000 : ℚ), (13859681243667/16250000000000 : ℚ), (397213191541/263671875000 : ℚ)]
          pairLower := ![(23/448 : ℚ), (11/28 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(11/32 : ℚ), (5/8 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(661656597411/5000000000000 : ℚ),(1323313194823/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1380473422471/5000000000000 : ℚ),(2760946844943/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2842739149/10000000000000 : ℚ),(56854783/200000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-2804291764707/25000000000000 : ℚ), (-11/5 : ℚ), (-2613770220239/12500000000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (2584693759721/6250000000000 : ℚ), (16/5 : ℚ), (3966067578751/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-1857679188757/327500000000000 : ℚ), (-3910974742617/16250000000000 : ℚ), (-47922991328953/67500000000000 : ℚ)]
          pairSlope := ![(458262641179/4093750000000 : ℚ), (6017858729561/8125000000000 : ℚ), (3179065083533/2109375000000 : ℚ)]
          pairLower := ![(23/448 : ℚ), (11/28 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(11/32 : ℚ), (5/8 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(101974245989/2000000000000 : ℚ),(254935614973/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(950461898267/10000000000000 : ℚ),(237615474567/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(64617343993/500000000000 : ℚ),(1292346879861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3172854063/16000000000 : ℚ),(30984902959/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(11675069/156250000000 : ℚ),(747204417/10000000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(983260113263/5000000000000 : ℚ),(1966520226527/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell100Data) spanValid reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-3413936751041/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (11531301296537/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-82508060373/29687500000000 : ℚ), (-40720736998971/290000000000000 : ℚ), (-792332097914951/890000000000000 : ℚ)]
          pairSlope := ![(1161587022547/7421875000000 : ℚ), (2732855222951/4531250000000 : ℚ), (5045177295277/2781250000000 : ℚ)]
          pairLower := ![(1/56 : ℚ), (2/7 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (61/112 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121926312537/1000000000000 : ℚ),(1219263125371/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2620750294667/10000000000000 : ℚ),(655187573667/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1434463000231/2000000000000 : ℚ),(1793078750289/2500000000000 : ℚ)⟩] }
        { offset := ![(-289478803193/50000000000000 : ℚ), (-8920155138459/25000000000000 : ℚ), (-11/5 : ℚ), (-1900957592727/10000000000000 : ℚ)]
          slope := ![(-336848061881/6250000000000 : ℚ), (5726795524623/6250000000000 : ℚ), (16/5 : ℚ), (3714564870907/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-2434637256277/1425000000000000 : ℚ), (-6941835816359/58000000000000 : ℚ), (-223806297051959/222500000000000 : ℚ)]
          pairSlope := ![(2133481703843/22265625000000 : ℚ), (8744303623377/18125000000000 : ℚ), (5288868751089/2781250000000 : ℚ)]
          pairLower := ![(1/56 : ℚ), (2/7 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (61/112 : ℚ), (397/448 : ℚ)]
          anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1621846388809/10000000000000 : ℚ),(162184638881/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27002238533/312500000000 : ℚ),(864071633057/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(2863397762311/10000000000000 : ℚ),(357924720289/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1857282435453/10000000000000 : ℚ),(928641217727/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25456477/10000000000000 : ℚ),(12728239/5000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(602979633779/2000000000000 : ℚ),(47107783889/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(152404278513/5000000000000 : ℚ),(304808557027/10000000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(679266156253/1000000000000 : ℚ),(6792661562531/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (1/2 : ℚ)
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-31428474000963/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (85025057917811/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-76415212717177/1190000000000000 : ℚ), (-18940103231699/95000000000000 : ℚ), (-4423674482687/3125000000000 : ℚ)]
            pairSlope := ![(7484754705987/18593750000000 : ℚ), (8447337877223/11875000000000 : ℚ), (7548674482687/3125000000000 : ℚ)]
            pairLower := ![(19/104 : ℚ), (3/8 : ℚ), (89/104 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (61/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2244891000067/10000000000000 : ℚ),(561222750017/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38647753599/100000000000 : ℚ),(3864775359901/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11658447801/1250000000000 : ℚ),(93267582409/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1303199278521/2000000000000 : ℚ),(3257998196303/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-66749184426141/50000000000000 : ℚ), (-11/5 : ℚ), (-19338371341297/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (14186626162797/6250000000000 : ℚ), (16/5 : ℚ), (6053216437449/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-294036829529/5950000000000 : ℚ), (-8413149320621/47500000000000 : ℚ), (-16137949773571/9375000000000 : ℚ)]
            pairSlope := ![(2188520769487/7437500000000 : ℚ), (349061739117/593750000000 : ℚ), (25512949773571/9375000000000 : ℚ)]
            pairLower := ![(19/104 : ℚ), (3/8 : ℚ), (89/104 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (61/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(3034053837551/5000000000000 : ℚ),(6068107675103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(879016879149/5000000000000 : ℚ),(1758033758299/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(3546656540699/5000000000000 : ℚ),(7093313081399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(756652054681/2500000000000 : ℚ),(121064328749/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43401509779/10000000000000 : ℚ),(2170075489/500000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1214986160813/2000000000000 : ℚ),(3037465402033/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-20967989083899/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (65719691980877/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-220031523939277/6255000000000000 : ℚ), (-46168459776463/410000000000000 : ℚ), (-1004289622826437/790000000000000 : ℚ)]
              pairSlope := ![(26257763008841/97734375000000 : ℚ), (648026402261/1281250000000 : ℚ), (13883470280953/6171875000000 : ℚ)]
              pairLower := ![(17/112 : ℚ), (2/7 : ℚ), (27/32 : ℚ)]
              pairUpper := ![(305/832 : ℚ), (15/32 : ℚ), (781/832 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1497713505991/10000000000000 : ℚ),(187214188249/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2987258726403/10000000000000 : ℚ),(746814681601/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(126623818643/2000000000000 : ℚ),(19784971663/312500000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(4201662844257/5000000000000 : ℚ),(1680665137703/2000000000000 : ℚ)⟩] }
            { offset := ![(-289478803193/50000000000000 : ℚ), (-10065162667027/10000000000000 : ℚ), (-11/5 : ℚ), (-12075123737201/50000000000000 : ℚ)]
              slope := ![(-336848061881/6250000000000 : ℚ), (11682981830689/6250000000000 : ℚ), (16/5 : ℚ), (4378980311961/6250000000000 : ℚ)]
              radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
              pairOffset := ![(-50848863105703/2085000000000000 : ℚ), (-7517368278827/82000000000000 : ℚ), (-1199018721457989/790000000000000 : ℚ)]
              pairSlope := ![(5749236484901/32578125000000 : ℚ), (2462586411747/6406250000000 : ℚ), (6139630378999/2468750000000 : ℚ)]
              pairLower := ![(17/112 : ℚ), (2/7 : ℚ), (27/32 : ℚ)]
              pairUpper := ![(305/832 : ℚ), (15/32 : ℚ), (781/832 : ℚ)]
              anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1143768484889/2500000000000 : ℚ),(4575073939557/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548869260781/5000000000000 : ℚ),(1097738521563/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(365093182209/625000000000 : ℚ),(1168298183069/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109474507799/500000000000 : ℚ),(2189490155981/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(959398129/400000000000 : ℚ),(11992476613/5000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(2903047347289/5000000000000 : ℚ),(5806094694579/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(403055490691/10000000000000 : ℚ),(100763872673/2500000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(8167490994193/10000000000000 : ℚ),(4083745497097/5000000000000 : ℚ)⟩] }
          )
          (.split 0 (3/4 : ℚ)
            (.cell
              { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-28307032925329/80000000000000 : ℚ)]
                slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (79549528184907/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-6921812110197/89750000000000 : ℚ), (-42179070718013/310000000000000 : ℚ), (-393232801661/250000000000 : ℚ)]
                pairSlope := ![(11404268129943/28046875000000 : ℚ), (2692229607221/4843750000000 : ℚ), (643232801661/250000000000 : ℚ)]
                pairLower := ![(17/72 : ℚ), (37/112 : ℚ), (37/40 : ℚ)]
                pairUpper := ![(89/208 : ℚ), (15/32 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(505482730809/2500000000000 : ℚ),(2021930923237/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112996488899/312500000000 : ℚ),(3615887644769/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(37765928299/2000000000000 : ℚ),(23603705187/1250000000000 : ℚ)⟩, ⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-289478803193/50000000000000 : ℚ), (-17305269078499/10000000000000 : ℚ), (-11/5 : ℚ), (-17122103726747/50000000000000 : ℚ)]
                slope := ![(-336848061881/6250000000000 : ℚ), (3391501538063/1250000000000 : ℚ), (16/5 : ℚ), (1113455956319/1250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-213195532037009/3590000000000000 : ℚ), (-3516585864059/31000000000000 : ℚ), (-728958725749/375000000000 : ℚ)]
                pairSlope := ![(13161215037321/44875000000000 : ℚ), (4173680461741/9687500000000 : ℚ), (1103958725749/375000000000 : ℚ)]
                pairLower := ![(17/72 : ℚ), (37/112 : ℚ), (37/40 : ℚ)]
                pairUpper := ![(89/208 : ℚ), (15/32 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1966507849829/2500000000000 : ℚ),(7866031399317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194569360531/1250000000000 : ℚ),(1556554884249/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(8478753845157/10000000000000 : ℚ),(4239376922579/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2783639890797/10000000000000 : ℚ),(1391819945399/5000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(49310858559/5000000000000 : ℚ),(98621717119/10000000000000 : ℚ)⟩, ⟨(288900201311/10000000000000 : ℚ),(9028131291/312500000000 : ℚ)⟩, ⟨(7792082548501/10000000000000 : ℚ),(3896041274251/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(661066804183/10000000000000 : ℚ),(82633350523/1250000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-24462604071217/80000000000000 : ℚ)]
                slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (72493231322831/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-36100115495599/550000000000000 : ℚ), (-64751573637623/650000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
                pairSlope := ![(1589940268083/4296875000000 : ℚ), (4675104948507/10156250000000 : ℚ), (1002227208449/390625000000 : ℚ)]
                pairLower := ![(7/32 : ℚ), (2/7 : ℚ), (59/64 : ℚ)]
                pairUpper := ![(59/144 : ℚ), (193/448 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(436832215557/2500000000000 : ℚ),(1747328862229/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(329514687831/1000000000000 : ℚ),(3295146878311/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(429849259671/5000000000000 : ℚ),(859698519343/10000000000000 : ℚ)⟩, ⟨(986888438677/10000000000000 : ℚ),(493444219339/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-289478803193/50000000000000 : ℚ), (-17305269078499/10000000000000 : ℚ), (-11/5 : ℚ), (-14447485876909/50000000000000 : ℚ)]
                slope := ![(-336848061881/6250000000000 : ℚ), (3391501538063/1250000000000 : ℚ), (16/5 : ℚ), (4953700163383/6250000000000 : ℚ)]
                radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
                pairOffset := ![(-13567887164131/275000000000000 : ℚ), (-51439596141119/650000000000000 : ℚ), (-302118711077/156250000000 : ℚ)]
                pairSlope := ![(4483413071361/17187500000000 : ℚ), (1729217816683/5078125000000 : ℚ), (458368711077/156250000000 : ℚ)]
                pairLower := ![(7/32 : ℚ), (2/7 : ℚ), (59/64 : ℚ)]
                pairUpper := ![(59/144 : ℚ), (193/448 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1966507849829/2500000000000 : ℚ),(7866031399317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131340780699/1000000000000 : ℚ),(1313407806991/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(8478753845157/10000000000000 : ℚ),(4239376922579/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2476850081691/10000000000000 : ℚ),(619212520423/2500000000000 : ℚ)⟩]
                lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(3854078222307/5000000000000 : ℚ),(1541631288923/2000000000000 : ℚ)⟩]
                upperPowers := ![⟨(575395501951/10000000000000 : ℚ),(4495277359/78125000000 : ℚ)⟩, ⟨(67560638297/1000000000000 : ℚ),(675606382971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-5462470087891/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (77759153611843/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-34781418827897/645000000000000 : ℚ), (-4200363992943/16250000000000 : ℚ), (-110390557816601/110000000000000 : ℚ)]
          pairSlope := ![(930363337141/2519531250000 : ℚ), (13859681243667/16250000000000 : ℚ), (3350046320913/1718750000000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (11/28 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(29/64 : ℚ), (5/8 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(390176434849/2000000000000 : ℚ),(975441087123/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(883626745589/2500000000000 : ℚ),(3534506982357/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
        { offset := ![(-1678466809/50000000000000 : ℚ), (-5188658954947/10000000000000 : ℚ), (-11/5 : ℚ), (-656961176453/2000000000000 : ℚ)]
          slope := ![(9765625001/6250000000000 : ℚ), (7408235875437/6250000000000 : ℚ), (16/5 : ℚ), (5410218785687/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-3274035793937/80625000000000 : ℚ), (-3910974742617/16250000000000 : ℚ), (-127041973115769/110000000000000 : ℚ)]
          pairSlope := ![(2669461645067/10078125000000 : ℚ), (6017858729561/8125000000000 : ℚ), (3574449799469/1718750000000 : ℚ)]
          pairLower := ![(37/224 : ℚ), (11/28 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(29/64 : ℚ), (5/8 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(589620335789/2500000000000 : ℚ),(2358481343157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(746546791423/5000000000000 : ℚ),(1493093582847/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1852058968859/5000000000000 : ℚ),(3704117937719/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2705109392843/10000000000000 : ℚ),(676277348211/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31437779123/10000000000000 : ℚ),(7859444781/2500000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(3723378859933/10000000000000 : ℚ),(1861689429967/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (1/2 : ℚ)
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-42607359475433/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (103192847925343/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17142868338737/107000000000000 : ℚ), (-3258348530093/10000000000000 : ℚ), (-2333434688947/1593750000000 : ℚ)]
            pairSlope := ![(5435088935367/8359375000000 : ℚ), (3002077891/3125000000 : ℚ), (3927184688947/1593750000000 : ℚ)]
            pairLower := ![(127/416 : ℚ), (15/32 : ℚ), (365/416 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380422852459/1250000000000 : ℚ),(3043382819673/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2345291998303/5000000000000 : ℚ),(4690583996607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76556764217/2000000000000 : ℚ),(191391910543/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(6979088700809/10000000000000 : ℚ),(697908870081/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-18194866054873/12500000000000 : ℚ), (-11/5 : ℚ), (-172221607013/312500000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (15055792194091/6250000000000 : ℚ), (16/5 : ℚ), (7721741583109/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-37236885712409/267500000000000 : ℚ), (-1563272083297/5000000000000 : ℚ), (-950667178157/531250000000 : ℚ)]
            pairSlope := ![(442617063109/835937500000 : ℚ), (1337228144623/1562500000000 : ℚ), (1481917178157/531250000000 : ℚ)]
            pairLower := ![(127/416 : ℚ), (15/32 : ℚ), (365/416 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(6616314929043/10000000000000 : ℚ),(1654078732261/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2505041556551/10000000000000 : ℚ),(313130194569/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1505579219409/2000000000000 : ℚ),(3763948048523/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1930435395777/5000000000000 : ℚ),(772174158311/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(224426041371/10000000000000 : ℚ),(56106510343/2500000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(6580191127329/10000000000000 : ℚ),(658019112733/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-6884164863483/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (90091124898027/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-126527348036001/970000000000000 : ℚ), (-4217650496023/19000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(21772536348381/37890625000000 : ℚ), (2256215656793/2968750000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(125/448 : ℚ), (11/28 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(55/104 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491726061677/2000000000000 : ℚ),(1229315154193/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255940695733/625000000000 : ℚ),(4095051131729/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74718476129/2500000000000 : ℚ),(298873904517/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-18194866054873/12500000000000 : ℚ), (-11/5 : ℚ), (-10748582061749/25000000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (15055792194091/6250000000000 : ℚ), (16/5 : ℚ), (6510053842327/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-53255628155251/485000000000000 : ℚ), (-9527633463643/47500000000000 : ℚ), (-2333737898817/1328125000000 : ℚ)]
            pairSlope := ![(17196765103973/37890625000000 : ℚ), (189585286387/296875000000 : ℚ), (3661862898817/1328125000000 : ℚ)]
            pairLower := ![(125/448 : ℚ), (11/28 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(55/104 : ℚ), (9/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(6616314929043/10000000000000 : ℚ),(1654078732261/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1954287647589/10000000000000 : ℚ),(195428764759/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1505579219409/2000000000000 : ℚ),(3763948048523/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3255026921163/10000000000000 : ℚ),(813756730291/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(168276083983/10000000000000 : ℚ),(10517255249/625000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(3169068550591/5000000000000 : ℚ),(6338137101183/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1302128728201/10000000000000 : ℚ),(651064364101/5000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell101Data) spanValid reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_range_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-23363699498227/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (70403614539291/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11063049619129/350000000000000 : ℚ), (-48504668162213/115000000000000 : ℚ), (-275435294524853/485000000000000 : ℚ)]
          pairSlope := ![(763294542929/2734375000000 : ℚ), (1024992506881/898437500000 : ℚ), (4167872890153/3031250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1/2 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (79/112 : ℚ), (349/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-2768068649079/50000000000000 : ℚ), (-11/5 : ℚ), (-2739017720929/10000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (318125959219/1250000000000 : ℚ), (16/5 : ℚ), (4774862353131/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-155241168613/7000000000000 : ℚ), (-97305523224433/230000000000000 : ℚ), (-144922980535897/242500000000000 : ℚ)]
          pairSlope := ![(102663276389/546875000000 : ℚ), (7645865744951/7187500000000 : ℚ), (10188408580021/7578125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1/2 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (79/112 : ℚ), (349/448 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(12582130223/500000000000 : ℚ),(251642604461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(622504027483/5000000000000 : ℚ),(1245008054967/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(795314898047/10000000000000 : ℚ),(6213397641/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477486235313/2000000000000 : ℚ),(1193715588283/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(263101100693/5000000000000 : ℚ),(526202201387/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(4497298577097/10000000000000 : ℚ),(2248649288549/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-31312365563623/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (84825032637917/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14326378380283/170000000000000 : ℚ), (-48504668162213/115000000000000 : ℚ), (-662201432739079/810000000000000 : ℚ)]
          pairSlope := ![(1209169370257/2656250000000 : ℚ), (1024992506881/898437500000 : ℚ), (21710476892377/12656250000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (1/2 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (79/112 : ℚ), (191/224 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-6445594003413/25000000000000 : ℚ), (-11/5 : ℚ), (-19255262689451/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (4580352713039/6250000000000 : ℚ), (16/5 : ℚ), (6035319557387/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-2273698705863/34000000000000 : ℚ), (-97305523224433/230000000000000 : ℚ), (-61458226586569/67500000000000 : ℚ)]
          pairSlope := ![(905824851979/2656250000000 : ℚ), (7645865744951/7187500000000 : ℚ), (7475852403817/4218750000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (1/2 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (79/112 : ℚ), (191/224 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(1171926182437/10000000000000 : ℚ),(585963091219/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218809803289/1250000000000 : ℚ),(1750478426313/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2290176356519/10000000000000 : ℚ),(57254408913/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3017659778693/10000000000000 : ℚ),(1508829889347/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(700266176091/2500000000000 : ℚ),(560212940873/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(6005001448857/10000000000000 : ℚ),(3002500724429/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-40798290202009/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (100382686945233/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1111732818883/6600000000000 : ℚ), (-48504668162213/115000000000000 : ℚ), (-9137733957997/8125000000000 : ℚ)]
          pairSlope := ![(345280708579/515625000000 : ℚ), (1024992506881/898437500000 : ℚ), (21213873197951/10156250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1/2 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (79/112 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(4051237758979/5000000000000 : ℚ),(8102475517959/10000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-453425821749/625000000000 : ℚ), (-11/5 : ℚ), (-26198813213273/50000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (9328137447933/6250000000000 : ℚ), (16/5 : ℚ), (7458322137997/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-6082806675631/41250000000000 : ℚ), (-97305523224433/230000000000000 : ℚ), (-85633899901513/65000000000000 : ℚ)]
          pairSlope := ![(1416075630137/2578125000000 : ℚ), (7645865744951/7187500000000 : ℚ), (2302704405351/1015625000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1/2 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (79/112 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3297642339991/10000000000000 : ℚ),(412205292499/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1190855146057/5000000000000 : ℚ),(476342058423/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2332034361983/5000000000000 : ℚ),(4664068723967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1864580534499/5000000000000 : ℚ),(3729161068999/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(4538664671697/10000000000000 : ℚ),(2269332335849/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(41447778481/250000000000 : ℚ),(1657911139241/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(7828242393627/10000000000000 : ℚ),(1957060598407/2500000000000 : ℚ)⟩] }
      )
      (.split 0 (1/2 : ℚ)
        (.cell
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-56036024911773/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (122847369522383/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-147251978454897/475000000000000 : ℚ), (-2465455935179/5000000000000 : ℚ), (-9930590725397/6562500000000 : ℚ)]
            pairSlope := ![(28229118728109/29687500000000 : ℚ), (2425705121/1953125000 : ℚ), (16493090725397/6562500000000 : ℚ)]
            pairLower := ![(89/208 : ℚ), (9/16 : ℚ), (187/208 : ℚ)]
            pairUpper := ![(21/32 : ℚ), (79/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2001286603991/5000000000000 : ℚ),(4002573207983/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2791985670963/5000000000000 : ℚ),(5583971341927/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(7462601426861/10000000000000 : ℚ),(3731300713431/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849623434261/50000000000000 : ℚ), (-15834819873197/10000000000000 : ℚ), (-11/5 : ℚ), (-37901833166997/50000000000000 : ℚ)]
            slope := ![(706180516779/6250000000000 : ℚ), (3190644539581/1250000000000 : ℚ), (16/5 : ℚ), (9613940342579/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-140977152534173/475000000000000 : ℚ), (-80861789198473/160000000000000 : ℚ), (-121989905491/65625000000 : ℚ)]
            pairSlope := ![(25178783534021/29687500000000 : ℚ), (2360955207821/2000000000000 : ℚ), (187614905491/65625000000 : ℚ)]
            pairLower := ![(89/208 : ℚ), (9/16 : ℚ), (187/208 : ℚ)]
            pairUpper := ![(21/32 : ℚ), (79/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3598822698453/5000000000000 : ℚ),(7197645396907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1722810598499/5000000000000 : ℚ),(3445621196999/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(997076418619/1250000000000 : ℚ),(7976611348953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4806970171289/10000000000000 : ℚ),(480697017129/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(661066804183/10000000000000 : ℚ),(82633350523/1250000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(7113616838599/10000000000000 : ℚ),(35568084193/50000000000 : ℚ)⟩]
            upperPowers := ![⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-9606643939891/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (111372208047441/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-338524388263/1240000000000 : ℚ), (-9512291258151/25000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(4256355816661/4843750000000 : ℚ), (1653570436567/1562500000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1/2 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(131/208 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1012474618613/2000000000000 : ℚ),(2531186546533/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849623434261/50000000000000 : ℚ), (-15834819873197/10000000000000 : ℚ), (-11/5 : ℚ), (-3959981366463/6250000000000 : ℚ)]
            slope := ![(706180516779/6250000000000 : ℚ), (3190644539581/1250000000000 : ℚ), (16/5 : ℚ), (1699772981611/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-15880027542417/62000000000000 : ℚ), (-748575544891/2000000000000 : ℚ), (-400695305589/218750000000 : ℚ)]
            pairSlope := ![(3721468074961/4843750000000 : ℚ), (37742702567/39062500000 : ℚ), (619445305589/218750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1/2 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(131/208 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3598822698453/5000000000000 : ℚ),(7197645396907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(575997289667/2000000000000 : ℚ),(179999153021/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(997076418619/1250000000000 : ℚ),(7976611348953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4249432454027/10000000000000 : ℚ),(1062358113507/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(3451386736027/5000000000000 : ℚ),(1380554694411/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(284692146719/1250000000000 : ℚ),(2277537173753/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell110Data) spanValid reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 3 (1/2 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-8479213562951/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (102866902435209/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1002463588797/6200000000000 : ℚ), (-131156386939203/200000000000000 : ℚ), (-9554939906436461/11070000000000000 : ℚ)]
          pairSlope := ![(313881734157/484375000000 : ℚ), (9236093978363/6250000000000 : ℚ), (307374300808757/172968750000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (71/104 : ℚ)]
          pairUpper := ![(71/128 : ℚ), (167/224 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605658111639/2000000000000 : ℚ),(757072639549/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4675768292509/10000000000000 : ℚ),(467576829251/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩] }
        { offset := ![(-416050303991/5000000000000 : ℚ), (-169145348921/625000000000 : ℚ), (-11/5 : ℚ), (-13698256192889/25000000000000 : ℚ)]
          slope := ![(2104918534019/6250000000000 : ℚ), (4735607308133/6250000000000 : ℚ), (16/5 : ℚ), (7691092412279/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-5438172513507/38750000000000 : ℚ), (-7027694958923/10000000000000 : ℚ), (-3579538886711867/3690000000000000 : ℚ)]
          pairSlope := ![(1275057022257/2421875000000 : ℚ), (114590372211/78125000000 : ℚ), (6676421541881/3603515625000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (71/104 : ℚ)]
          pairUpper := ![(71/128 : ℚ), (167/224 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(1230147992151/10000000000000 : ℚ),(153768499019/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2490592035069/10000000000000 : ℚ),(249059203507/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(1183901827033/5000000000000 : ℚ),(2367803654067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3845546206139/10000000000000 : ℚ),(192277310307/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(147397471809/500000000000 : ℚ),(2947949436181/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9480578321/62500000000 : ℚ),(1516892531361/10000000000000 : ℚ)⟩, ⟨(3052734813/7812500000 : ℚ),(3907500560641/10000000000000 : ℚ)⟩, ⟨(1617394595337/2500000000000 : ℚ),(6469578381349/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-48223793122873/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (111653197479109/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5799969884989/25000000000000 : ℚ), (-286654357288089/370000000000000 : ℚ), (-45739243296761/51562500000000 : ℚ)]
            pairSlope := ![(607653726683/781250000000 : ℚ), (2372836957547/1445312500000 : ℚ), (92444710197203/51562500000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (151/208 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (11/14 : ℚ), (47/56 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215284790727/625000000000 : ℚ),(3444556651633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5075145339959/10000000000000 : ℚ),(126878633499/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(6176636379739/10000000000000 : ℚ),(308831818987/500000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-2739017720929/10000000000000 : ℚ), (-11/5 : ℚ), (-1989134802221/3125000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (4774862353131/6250000000000 : ℚ), (16/5 : ℚ), (1705165969893/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-5271681817159/25000000000000 : ℚ), (-315614136908723/370000000000000 : ℚ), (-549494617899113/550000000000000 : ℚ)]
            pairSlope := ![(1026388173321/1562500000000 : ℚ), (9677396719571/5781250000000 : ℚ), (2009368834837/1074218750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (151/208 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (11/14 : ℚ), (47/56 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(622504027483/5000000000000 : ℚ),(1245008054967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2893286985047/10000000000000 : ℚ),(361660873131/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(477486235313/2000000000000 : ℚ),(1193715588283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1065728731183/2500000000000 : ℚ),(4262914924733/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(11214336439/31250000000 : ℚ),(3588587660481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(178386293011/312500000000 : ℚ),(5708361376353/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-56668112384923/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (123727392499227/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16569470839793/50000000000000 : ℚ), (-286654357288089/370000000000000 : ℚ), (-1565214340718081/1432500000000000 : ℚ)]
            pairSlope := ![(473414173427/488281250000 : ℚ), (2372836957547/1445312500000 : ℚ), (9149493033499/4476562500000 : ℚ)]
            pairLower := ![(395/832 : ℚ), (45/64 : ℚ), (661/832 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (11/14 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4047722313207/10000000000000 : ℚ),(505965289151/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(702996548291/1250000000000 : ℚ),(5623972386329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(644574128373/5000000000000 : ℚ),(1289148256747/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(5311471631831/10000000000000 : ℚ),(663933953979/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(7322349221611/10000000000000 : ℚ),(1830587305403/2500000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-1199993259963/1562500000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (9700599270373/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1593647704923/5000000000000 : ℚ), (-315614136908723/370000000000000 : ℚ), (-607741303623993/477500000000000 : ℚ)]
            pairSlope := ![(338103988859/390625000000 : ℚ), (9677396719571/5781250000000 : ℚ), (1315999300161/596875000000 : ℚ)]
            pairLower := ![(395/832 : ℚ), (45/64 : ℚ), (661/832 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (11/14 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3490889483527/10000000000000 : ℚ),(436361185441/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2425149817593/5000000000000 : ℚ),(4850299635187/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(921968454747/10000000000000 : ℚ),(230492113687/2500000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(4789057221857/10000000000000 : ℚ),(2394528610929/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(6958286837507/10000000000000 : ℚ),(1739571709377/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-36876332079829/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (94129578622871/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15054662328809/96000000000000 : ℚ), (-233886208782681/430000000000000 : ℚ), (-346553443442721/430000000000000 : ℚ)]
          pairSlope := ![(18973062553289/30000000000000 : ℚ), (882487111891/671875000000 : ℚ), (5733057793411/3359375000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (17/28 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(113/208 : ℚ), (45/64 : ℚ), (359/416 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1317011859993/5000000000000 : ℚ),(2634023719987/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(427861721013/1000000000000 : ℚ),(4278617210131/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(933816520151/5000000000000 : ℚ),(1867633040303/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(833514361937/1250000000000 : ℚ),(6668114895497/10000000000000 : ℚ)⟩] }
        { offset := ![(-416050303991/5000000000000 : ℚ), (-169145348921/625000000000 : ℚ), (-11/5 : ℚ), (-11645943601351/25000000000000 : ℚ)]
          slope := ![(2104918534019/6250000000000 : ℚ), (4735607308133/6250000000000 : ℚ), (16/5 : ℚ), (6879006834203/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-64921595309833/480000000000000 : ℚ), (-243166599364697/430000000000000 : ℚ), (-385474853490533/430000000000000 : ℚ)]
          pairSlope := ![(3061187989873/6000000000000 : ℚ), (8499410775849/6718750000000 : ℚ), (739857730183/419921875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (17/28 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(113/208 : ℚ), (45/64 : ℚ), (359/416 : ℚ)]
          anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(1230147992151/10000000000000 : ℚ),(153768499019/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2117444291153/10000000000000 : ℚ),(1058722145577/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(1183901827033/5000000000000 : ℚ),(2367803654067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3439503417101/10000000000000 : ℚ),(1719751708551/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(177401938151/1250000000000 : ℚ),(1419215505209/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(390017051539/625000000000 : ℚ),(49922182597/80000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-43067453966933/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (103900578599983/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-64453737253/281250000000 : ℚ), (-33368402523681/50000000000000 : ℚ), (-857117370016521/1030000000000000 : ℚ)]
            pairSlope := ![(541990360457/703125000000 : ℚ), (9339185337181/6250000000000 : ℚ), (13867970295153/8046875000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(29/52 : ℚ), (3/4 : ℚ), (43/52 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1538123355961/5000000000000 : ℚ),(3076246711923/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2361376786363/5000000000000 : ℚ),(4722753572727/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2007175278047/10000000000000 : ℚ),(62724227439/312500000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(370603123409/625000000000 : ℚ),(1185929994909/2000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-2739017720929/10000000000000 : ℚ), (-11/5 : ℚ), (-27902010155181/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (4774862353131/6250000000000 : ℚ), (16/5 : ℚ), (7788376284283/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-18702850860971/90000000000000 : ℚ), (-3586147346849/5000000000000 : ℚ), (-955611617015387/1030000000000000 : ℚ)]
            pairSlope := ![(182632919807/281250000000 : ℚ), (1859193980329/1250000000000 : ℚ), (28651115629539/16093750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(29/52 : ℚ), (3/4 : ℚ), (43/52 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(622504027483/5000000000000 : ℚ),(1245008054967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1268273188871/5000000000000 : ℚ),(2536546377743/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(477486235313/2000000000000 : ℚ),(1193715588283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3894188142141/10000000000000 : ℚ),(1947094071071/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3086689107/20000000000 : ℚ),(1543344553501/10000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(2721813492129/5000000000000 : ℚ),(5443626984259/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-50942505577261/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (115618856099549/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1806498358416533/5650000000000000 : ℚ), (-33368402523681/50000000000000 : ℚ), (-9163257307789/8750000000000 : ℚ)]
            pairSlope := ![(2612952593251/2758789062500 : ℚ), (9339185337181/6250000000000 : ℚ), (544339067649/273437500000 : ℚ)]
            pairLower := ![(421/896 : ℚ), (37/56 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(8/13 : ℚ), (3/4 : ℚ), (23/26 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1819375199187/5000000000000 : ℚ),(29110003187/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5255402549979/10000000000000 : ℚ),(262770127499/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(125293556491/1000000000000 : ℚ),(1252935564911/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1315598136719/5000000000000 : ℚ),(2631196273439/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(7137972034599/10000000000000 : ℚ),(35689860173/50000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-33923509607633/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (1781647587547/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-215881078827407/706250000000000 : ℚ), (-3586147346849/5000000000000 : ℚ), (-308966407252339/255000000000000 : ℚ)]
            pairSlope := ![(37094566081937/44140625000000 : ℚ), (1859193980329/1250000000000 : ℚ), (849971347927/398437500000 : ℚ)]
            pairLower := ![(421/896 : ℚ), (37/56 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(8/13 : ℚ), (3/4 : ℚ), (23/26 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1541977709437/5000000000000 : ℚ),(24671643351/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4454118968867/10000000000000 : ℚ),(1113529742217/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(445950936303/5000000000000 : ℚ),(891901872607/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2114799655527/10000000000000 : ℚ),(264349956941/1250000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(6754829039101/10000000000000 : ℚ),(3377414519551/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1110Data) spanValid reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-12244004092073/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (129962742266357/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-42300257587687/112500000000000 : ℚ), (-204693406495953/290000000000000 : ℚ), (-1959779542112021/1530000000000000 : ℚ)]
          pairSlope := ![(29980799303663/28125000000000 : ℚ), (7041802549411/4531250000000 : ℚ), (216260475081833/95625000000000 : ℚ)]
          pairLower := ![(49/104 : ℚ), (21/32 : ℚ), (175/208 : ℚ)]
          pairUpper := ![(11/16 : ℚ), (11/14 : ℚ), (53/56 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩]
          lowerPowers := ![⟨(1262401602049/10000000000000 : ℚ),(25248032041/200000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(6218425888317/10000000000000 : ℚ),(3109212944159/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(214872865637/250000000000 : ℚ),(8594914625481/10000000000000 : ℚ)⟩] }
        { offset := ![(-6159301761489/50000000000000 : ℚ), (-9826178209843/10000000000000 : ℚ), (-11/5 : ℚ), (-42012089492777/50000000000000 : ℚ)]
          slope := ![(2756610578561/6250000000000 : ℚ), (2298311212169/1250000000000 : ℚ), (16/5 : ℚ), (10319112410791/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-18532899110087/50000000000000 : ℚ), (-222230747989147/290000000000000 : ℚ), (-13016779504021/8500000000000 : ℚ)]
          pairSlope := ![(3055217268597/3125000000000 : ℚ), (1771248457657/1132812500000 : ℚ), (13302422892031/5312500000000 : ℚ)]
          pairLower := ![(49/104 : ℚ), (21/32 : ℚ), (175/208 : ℚ)]
          pairUpper := ![(11/16 : ℚ), (11/14 : ℚ), (53/56 : ℚ)]
          anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1909640431489/5000000000000 : ℚ),(3819280862979/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(2872889015211/5000000000000 : ℚ),(5745778030423/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1031911241079/2000000000000 : ℚ),(1289889051349/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(449873876087/5000000000000 : ℚ),(35989910087/400000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(5753327335589/10000000000000 : ℚ),(575332733559/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(602979633779/2000000000000 : ℚ),(47107783889/156250000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(8384575819727/10000000000000 : ℚ),(524035988733/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-71889085191361/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (143951976035571/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-433914718143429/830000000000000 : ℚ), (-204693406495953/290000000000000 : ℚ), (-3223531228751/2062500000000 : ℚ)]
          pairSlope := ![(16878793663199/12968750000000 : ℚ), (7041802549411/4531250000000 : ℚ), (5286031228751/2062500000000 : ℚ)]
          pairLower := ![(229/416 : ℚ), (21/32 : ℚ), (383/416 : ℚ)]
          pairUpper := ![(3/4 : ℚ), (11/14 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1283733664131/2500000000000 : ℚ),(205397386261/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327163581899/500000000000 : ℚ),(6543271637981/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(968302206617/5000000000000 : ℚ),(387320882647/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(995863883233/1250000000000 : ℚ),(1593382213173/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-6159301761489/50000000000000 : ℚ), (-85944779835857/50000000000000 : ℚ), (-11/5 : ℚ), (-1582743779873/1562500000000 : ℚ)]
          slope := ![(2756610578561/6250000000000 : ℚ), (16879066849233/6250000000000 : ℚ), (16/5 : ℚ), (11734320145451/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-22509835064053/41500000000000 : ℚ), (-222230747989147/290000000000000 : ℚ), (-19898936456591/10312500000000 : ℚ)]
          pairSlope := ![(2033267822677/1621093750000 : ℚ), (1771248457657/1132812500000 : ℚ), (30211436456591/10312500000000 : ℚ)]
          pairLower := ![(229/416 : ℚ), (21/32 : ℚ), (383/416 : ℚ)]
          pairUpper := ![(3/4 : ℚ), (11/14 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(3906580901629/5000000000000 : ℚ),(7813161803259/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4604345541447/10000000000000 : ℚ),(575543192681/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(1054941678077/1250000000000 : ℚ),(8439533424617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234686402909/400000000000 : ℚ),(2933580036363/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1480385714211/10000000000000 : ℚ),(370096428553/2500000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1919010837373/2500000000000 : ℚ),(7676043349493/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-49999678514321/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (114252521358591/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-545347496969839/1770000000000000 : ℚ), (-233886208782681/430000000000000 : ℚ), (-1054519778794757/860000000000000 : ℚ)]
            pairSlope := ![(12816152797357/13828125000000 : ℚ), (882487111891/671875000000 : ℚ), (29556803529487/13437500000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (17/28 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(509/832 : ℚ), (45/64 : ℚ), (775/832 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(892851402041/2500000000000 : ℚ),(714281121633/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(519329642539/1000000000000 : ℚ),(5193296425391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1294508058909/5000000000000 : ℚ),(2589016117819/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(8226981762987/10000000000000 : ℚ),(2056745440747/2500000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-45663325271473/50000000000000 : ℚ), (-11/5 : ℚ), (-4149254782773/6250000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (10927610441219/6250000000000 : ℚ), (16/5 : ℚ), (8776095422391/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-324050501886709/1106250000000000 : ℚ), (-243166599364697/430000000000000 : ℚ), (-312939709373629/215000000000000 : ℚ)]
            pairSlope := ![(28280330928031/34570312500000 : ℚ), (8499410775849/6718750000000 : ℚ), (16246148041019/6718750000000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (17/28 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(509/832 : ℚ), (45/64 : ℚ), (775/832 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(2075605694157/5000000000000 : ℚ),(830242277663/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(603527968403/2000000000000 : ℚ),(94301245063/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(5463805220609/10000000000000 : ℚ),(546380522061/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(877609542239/2000000000000 : ℚ),(1097011927799/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(832310666511/10000000000000 : ℚ),(52019416657/625000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(2734493342171/5000000000000 : ℚ),(5468986684343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16603217087/80000000000 : ℚ),(518850533969/2500000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(1992098518817/2500000000000 : ℚ),(7968394075269/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-59677824325697/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (25573940011587/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3495586691455403/8130000000000000 : ℚ), (-33368402523681/50000000000000 : ℚ), (-977080362605537/755000000000000 : ℚ)]
            pairSlope := ![(18085515359093/15878906250000 : ℚ), (9339185337181/6250000000000 : ℚ), (3354165707711/1474609375000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (37/56 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(35/52 : ℚ), (3/4 : ℚ), (49/52 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1065675434387/2500000000000 : ℚ),(4262701737549/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2906129546771/5000000000000 : ℚ),(5812259093543/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(420811829641/1250000000000 : ℚ),(3366494637129/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(8492391854193/10000000000000 : ℚ),(4246195927097/5000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-10555065075451/10000000000000 : ℚ), (-11/5 : ℚ), (-509789205551/625000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (96568118269/50000000000 : ℚ), (16/5 : ℚ), (10110623827313/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-700781802227111/1626000000000000 : ℚ), (-3586147346849/5000000000000 : ℚ), (-1169867236823363/755000000000000 : ℚ)]
            pairSlope := ![(134509061888201/127031250000000 : ℚ), (1859193980329/1250000000000 : ℚ), (3718689484133/1474609375000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (37/56 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(35/52 : ℚ), (3/4 : ℚ), (49/52 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(1199439213119/2500000000000 : ℚ),(4797756852477/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3707557858551/10000000000000 : ℚ),(463444732319/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(1508876847953/2500000000000 : ℚ),(6035507391813/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(631913989207/1250000000000 : ℚ),(5055311913657/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1339009438293/10000000000000 : ℚ),(669504719147/5000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(5979885804749/10000000000000 : ℚ),(23919543219/40000000000 : ℚ)⟩]
            upperPowers := ![⟨(11004417959/39062500000 : ℚ),(563426199501/2000000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(8268310102677/10000000000000 : ℚ),(4134155051339/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-60203757611981/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (128585673658673/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-414672861273039/950000000000000 : ℚ), (-233886208782681/430000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(8544188097991/7421875000000 : ℚ), (882487111891/671875000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (17/28 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(283/416 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2150134200427/5000000000000 : ℚ),(860053680171/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5844803348121/10000000000000 : ℚ),(2922401674061/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1733309202581/5000000000000 : ℚ),(3466618405163/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-84216213872667/50000000000000 : ℚ), (-11/5 : ℚ), (-20600833829569/25000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (16644933990659/6250000000000 : ℚ), (16/5 : ℚ), (10181844168967/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-468914941095019/1068750000000000 : ℚ), (-243166599364697/430000000000000 : ℚ), (-163956128011/85937500000 : ℚ)]
            pairSlope := ![(71701272362993/66796875000000 : ℚ), (8499410775849/6718750000000 : ℚ), (249893628011/85937500000 : ℚ)]
            pairLower := ![(239/448 : ℚ), (17/28 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(283/416 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(957002430371/1250000000000 : ℚ),(7656019442969/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3745606150829/10000000000000 : ℚ),(374560615083/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(8322466995329/10000000000000 : ℚ),(832246699533/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5090922084483/10000000000000 : ℚ),(1272730521121/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1339009438293/10000000000000 : ℚ),(669504719147/5000000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(7501063719889/10000000000000 : ℚ),(750106371989/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2914861578139/10000000000000 : ℚ),(145743078907/500000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-69311359929389/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (28129099558439/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-546372082861649/973125000000000 : ℚ), (-33368402523681/50000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(6548644321583/4865625000000 : ℚ), (9339185337181/6250000000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(535/896 : ℚ), (37/56 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(19/26 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1210865424381/5000000000000 : ℚ),(2421730848763/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-87697582769673/50000000000000 : ℚ), (-11/5 : ℚ), (-48540810469797/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (3422996941343/1250000000000 : ℚ), (16/5 : ℚ), (11396489721671/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-2286668099508251/3892500000000000 : ℚ), (-3586147346849/5000000000000 : ℚ), (-1444650696741/742187500000 : ℚ)]
            pairSlope := ![(158794330625567/121640625000000 : ℚ), (1859193980329/1250000000000 : ℚ), (2186838196741/742187500000 : ℚ)]
            pairLower := ![(535/896 : ℚ), (37/56 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(19/26 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(3986253762257/5000000000000 : ℚ),(1594501504903/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2206400475899/5000000000000 : ℚ),(4412800951799/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(8557492353357/10000000000000 : ℚ),(4278746176679/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1139648972167/2000000000000 : ℚ),(1424561215209/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(960100013691/5000000000000 : ℚ),(1920200027383/10000000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩, ⟨(3906580901629/5000000000000 : ℚ),(7813161803259/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3665192671619/10000000000000 : ℚ),(183259633581/500000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1111Data) spanValid reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_range_split 3 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_range_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_range_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_range_split 2 cell0Proof cell1Proof

theorem certified : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/10:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(27/200:ℝ) := by norm_num [reserve]
  have hpL : (span.lower:ℝ)=(11/4:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.lower]
  have hpU : (span.upper:ℝ)=(16/5:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.upper]
  simpa only [HlawkaDualHalfClosedTree.CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta30HigherFacesSecondPart000
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1/4,0] : Fin 4 → ℝ) i) ((![1,0,1/8,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,1/2,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfEta19FacesSecondPart002.checkedPacket, HlawkaHalfEta30HigherFacesSecondPart000.checkedPacket⟩

#print axioms solution
