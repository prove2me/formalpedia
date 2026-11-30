-- Prove2me | solution 2 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_003
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:52:05.582733+00:00
-- url     : https://prove2.me/submissions/84420e91-6eb8-40af-bfa5-1e5c75bada9d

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
namespace HlawkaHalfEta19FacesSecondPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-13164394903321/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (69712009539507/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-63198661041/244140625000 : ℚ), (-359083644254661/2290000000000000 : ℚ), (-584396122313343399/1275850000000000000 : ℚ)]
          pairSlope := ![(-307339286041/244140625000 : ℚ), (796508766279/1145000000000 : ℚ), (50394164223149073/39870312500000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (43/162 : ℚ), (129/281 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (401/648 : ℚ), (1049/1296 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38718808539/1000000000000 : ℚ),(387188085391/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64548156981/500000000000 : ℚ),(1290963139621/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(565015437617/1000000000000 : ℚ),(5650154376171/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-1020775935513/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (26741571785731/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-406888319961/1562500000000 : ℚ), (-355086148582051/2290000000000000 : ℚ), (-18381715166853373/39870312500000000 : ℚ)]
          pairSlope := ![(-1969388319961/1562500000000 : ℚ), (195318065564127/286250000000000 : ℚ), (3140556615342477/2491894531250000 : ℚ)]
          pairLower := ![(-1 : ℚ), (43/162 : ℚ), (129/281 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (401/648 : ℚ), (1049/1296 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36456283411/1000000000000 : ℚ),(364562834111/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60776299513/500000000000 : ℚ),(1215525990261/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(5590734112511/10000000000000 : ℚ),(21838805127/39062500000 : ℚ)⟩] }
      )
      (.split 0 (1/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-348346939337/200000000000000 : ℚ), (-17/10 : ℚ), (-47764261926889/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-7081688365533/200000000000000 : ℚ), (27/10 : ℚ), (31386483987003/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2867187179513/110000000000000 : ℚ), (-314252171243173/725000000000000 : ℚ), (-350329347488925373/512905000000000000 : ℚ)]
            pairSlope := ![(-701372378489/1718750000000 : ℚ), (13227055720767/11328125000000 : ℚ), (1604494602325593/1025810000000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (883/1728 : ℚ), (358/605 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (229/324 : ℚ), (553/648 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(702415616571/5000000000000 : ℚ),(1404831233143/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1453077962361/5000000000000 : ℚ),(2906155924723/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1632021240291/10000000000000 : ℚ),(408005310073/2500000000000 : ℚ)⟩, ⟨(2425183810333/10000000000000 : ℚ),(1212591905167/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(3258932332579/5000000000000 : ℚ),(6517864665159/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-126270127561/80000000000000 : ℚ), (-7/4 : ℚ), (-18965637787261/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-2539833422621/80000000000000 : ℚ), (11/4 : ℚ), (61653374902031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2794635376917/110000000000000 : ℚ), (-4418398385462851/10150000000000000 : ℚ), (-709730297181612963/1025810000000000000 : ℚ)]
            pairSlope := ![(-1370462219703/3437500000000 : ℚ), (46020893363811/39648437500000 : ℚ), (10055868052278411/6411312500000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (883/1728 : ℚ), (358/605 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (229/324 : ℚ), (553/648 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(677344206687/5000000000000 : ℚ),(10837507307/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(280242613191/1000000000000 : ℚ),(2802426131911/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(789072048047/5000000000000 : ℚ),(315628819219/2000000000000 : ℚ)⟩, ⟨(295298374249/1250000000000 : ℚ),(2362386993993/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(1616601039109/2500000000000 : ℚ),(6466404156437/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-348346939337/200000000000000 : ℚ), (-17/10 : ℚ), (-5969153196763/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-7081688365533/200000000000000 : ℚ), (27/10 : ℚ), (116715757644927/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(46562091554057/4502500000000000 : ℚ), (-17401689420243/65000000000000 : ℚ), (-40079603858578759/64030000000000000 : ℚ)]
            pairSlope := ![(-975307967786763/2251250000000000 : ℚ), (19606745399337/22343750000000 : ℚ), (143157059911873469/96045000000000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (1045/2592 : ℚ), (315/562 : ℚ)]
            pairUpper := ![(33/1388 : ℚ), (539/864 : ℚ), (102/121 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(877816646581/10000000000000 : ℚ),(438908323291/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43228058387/200000000000 : ℚ),(2161402919351/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(412606513/10000000000000 : ℚ),(206303257/5000000000000 : ℚ)⟩, ⟨(2797065015503/10000000000000 : ℚ),(174816563469/625000000000 : ℚ)⟩, ⟨(630521592683/1000000000000 : ℚ),(6305215926831/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-126270127561/80000000000000 : ℚ), (-7/4 : ℚ), (-11748035548659/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-2539833422621/80000000000000 : ℚ), (11/4 : ℚ), (45456063019499/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(181817080798747/18010000000000000 : ℚ), (-138635286108543/520000000000000 : ℚ), (-79180450331121/125058593750000 : ℚ)]
            pairSlope := ![(-14885568062143/35175781250000 : ℚ), (154666640448657/178750000000000 : ℚ), (71683016859499573/48022500000000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (1045/2592 : ℚ), (315/562 : ℚ)]
            pairUpper := ![(33/1388 : ℚ), (539/864 : ℚ), (102/121 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(839145396331/10000000000000 : ℚ),(209786349083/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(129136542669/625000000000 : ℚ),(413236936541/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34224909/1000000000000 : ℚ),(342249091/10000000000000 : ℚ)⟩, ⟨(341480827729/1250000000000 : ℚ),(2731846621833/10000000000000 : ℚ)⟩, ⟨(6251593111671/10000000000000 : ℚ),(781449138959/1250000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-775464938703/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (11721000778677/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3999184162379/10375000000000 : ℚ), (0 : ℚ), (-12033249574136319/37354000000000000 : ℚ)]
          pairSlope := ![(-14374184162379/10375000000000 : ℚ), (8713537882641/40820312500000 : ℚ), (49900613010100223/46692500000000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (0 : ℚ), (43/119 : ℚ)]
          pairUpper := ![(-37/120 : ℚ), (1045/2592 : ℚ), (877/1124 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22807792313/10000000000000 : ℚ),(11403896157/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8682222799/400000000000 : ℚ),(27131946247/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(417210558413/10000000000000 : ℚ),(208605279207/5000000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(5117170196047/10000000000000 : ℚ),(319823137253/625000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-285290231293/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (4266475258991/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8069876199343/20750000000000 : ℚ), (0 : ℚ), (-6025504637552187/18677000000000000 : ℚ)]
          pairSlope := ![(-28819876199343/20750000000000 : ℚ), (756965180907/3710937500000 : ℚ), (49551473078569483/46692500000000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (0 : ℚ), (43/119 : ℚ)]
          pairUpper := ![(-37/120 : ℚ), (1045/2592 : ℚ), (877/1124 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10188936831/5000000000000 : ℚ),(20377873663/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19393069359/1000000000000 : ℚ),(193930693591/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(196687300109/5000000000000 : ℚ),(393374600219/10000000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(1263518294733/2500000000000 : ℚ),(5054073178933/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-7536480955271/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (49067165603007/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1247895260450113/14590000000000000 : ℚ), (-202796788379373/2950000000000000 : ℚ), (-34924343980059141/72342500000000000 : ℚ)]
            pairSlope := ![(-4279430252253/7295000000000 : ℚ), (9788661574317/23046875000000 : ℚ), (11680934961099873/9042812500000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (229/476 : ℚ)]
            pairUpper := ![(-491/3120 : ℚ), (2447/5184 : ℚ), (1811/2248 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44332240913/2000000000000 : ℚ),(110830602283/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90865121487/1000000000000 : ℚ),(908651214871/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(67873871967/10000000000000 : ℚ),(2121058499/312500000000 : ℚ)⟩, ⟨(658697842351/5000000000000 : ℚ),(1317395684703/10000000000000 : ℚ)⟩, ⟨(5578658635223/10000000000000 : ℚ),(697332329403/1250000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-2891893855631/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (18628784393043/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1227525731671887/14590000000000000 : ℚ), (-247052444407001/3687500000000000 : ℚ), (-422110618895295389/868110000000000000 : ℚ)]
            pairSlope := ![(-26168292561021/45593750000000 : ℚ), (47331912971871/115234375000000 : ℚ), (17478973891141/13564218750000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (229/476 : ℚ)]
            pairUpper := ![(-491/3120 : ℚ), (2447/5184 : ℚ), (1811/2248 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206563846829/10000000000000 : ℚ),(20656384683/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211690731739/2500000000000 : ℚ),(846762926957/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(247519239/40000000000 : ℚ),(61879809751/10000000000000 : ℚ)⟩, ⟨(253772571829/2000000000000 : ℚ),(634431429573/5000000000000 : ℚ)⟩, ⟨(27593443339/50000000000 : ℚ),(5518688667801/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-17964712508091/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (84785150971683/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2144567095281/1345000000000000 : ℚ), (-465414875781497/3365000000000000 : ℚ), (-4546311668288719/7757700000000000 : ℚ)]
            pairSlope := ![(-41850486629601/168125000000000 : ℚ), (15970703708547/26289062500000 : ℚ), (27834507812814479/19394250000000000 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (9/32 : ℚ), (515/952 : ℚ)]
            pairUpper := ![(-1/156 : ℚ), (701/1296 : ℚ), (467/562 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105674779459/2000000000000 : ℚ),(33023368581/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392523847091/2500000000000 : ℚ),(314019077673/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(951765070137/5000000000000 : ℚ),(76141205611/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2396589/2000000000000 : ℚ),(5991473/5000000000000 : ℚ)⟩, ⟨(15222820673/80000000000 : ℚ),(951426292063/5000000000000 : ℚ)⟩, ⟨(6065512827079/10000000000000 : ℚ),(151637820677/250000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-1401038764361/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (32711426585101/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4116058939143/2690000000000000 : ℚ), (-916900198226759/6730000000000000 : ℚ), (-459342894014462303/775770000000000000 : ℚ)]
            pairSlope := ![(-4015599008031/16812500000000 : ℚ), (31180513911309/52578125000000 : ℚ), (139228985443597217/96971250000000000 : ℚ)]
            pairLower := ![(-7/16 : ℚ), (9/32 : ℚ), (515/952 : ℚ)]
            pairUpper := ![(-1/156 : ℚ), (701/1296 : ℚ), (467/562 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50037098727/1000000000000 : ℚ),(500370987271/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297376605319/2000000000000 : ℚ),(371720756649/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(369188587489/2000000000000 : ℚ),(922971468723/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2327273/2500000000000 : ℚ),(9309093/10000000000000 : ℚ)⟩, ⟨(11532960711/62500000000 : ℚ),(1845273713761/10000000000000 : ℚ)⟩, ⟨(1502403416137/2500000000000 : ℚ),(6009613664549/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-34616601303667/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (128138226838317/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-51293487662387/7421000000000000 : ℚ), (-359083644254661/2290000000000000 : ℚ), (-248461907285031487/255170000000000000 : ℚ)]
          pairSlope := ![(-102784129736769/231906250000000 : ℚ), (796508766279/1145000000000 : ℚ), (76540256515044297/39870312500000000 : ℚ)]
          pairLower := ![(-119/195 : ℚ), (43/162 : ℚ), (205/281 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (401/648 : ℚ), (2345/2592 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1018135332459/10000000000000 : ℚ),(50906766623/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(474586025327/2000000000000 : ℚ),(593232531659/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(527124668309/2000000000000 : ℚ),(1317811670773/5000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(213401941101/500000000000 : ℚ),(4268038822021/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(7630819741797/10000000000000 : ℚ),(3815409870899/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-13663424856897/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (50041884815571/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-500588937408057/74210000000000000 : ℚ), (-355086148582051/2290000000000000 : ℚ), (-6663439502596709/6715000000000000 : ℚ)]
          pairSlope := ![(-10027792662537/23190625000000 : ℚ), (195318065564127/286250000000000 : ℚ), (1015690054705263/524609375000000 : ℚ)]
          pairLower := ![(-119/195 : ℚ), (43/162 : ℚ), (205/281 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (401/648 : ℚ), (2345/2592 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243989729587/2500000000000 : ℚ),(975958918349/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113731556399/500000000000 : ℚ),(2274631127981/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1285668391881/5000000000000 : ℚ),(2571336783763/10000000000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(4201271405001/10000000000000 : ℚ),(2100635702501/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(7592706058909/10000000000000 : ℚ),(759270605891/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-56717116680427/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (34971962969439/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(38160088286071/1045000000000000 : ℚ), (-359083644254661/2290000000000000 : ℚ), (-850920379913/608000000000 : ℚ)]
          pairSlope := ![(-10711223324269/78375000000000 : ℚ), (796508766279/1145000000000 : ℚ), (1458920379913/608000000000 : ℚ)]
          pairLower := ![(-27/65 : ℚ), (43/162 : ℚ), (243/281 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (401/648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1668150490599/10000000000000 : ℚ),(8340752453/50000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101192022481/312500000000 : ℚ),(3238144719393/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(186571840569/2000000000000 : ℚ),(466429601423/5000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩]
          upperPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-4518457560447/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (68915336941627/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(72454926325091/2090000000000000 : ℚ), (-355086148582051/2290000000000000 : ℚ), (-545564866879959/380000000000000 : ℚ)]
          pairSlope := ![(-10303726696523/78375000000000 : ℚ), (195318065564127/286250000000000 : ℚ), (925564866879959/380000000000000 : ℚ)]
          pairLower := ![(-27/65 : ℚ), (43/162 : ℚ), (243/281 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (401/648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322746968603/2000000000000 : ℚ),(201716855377/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(391564414441/1250000000000 : ℚ),(3132515315529/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(446384005617/5000000000000 : ℚ),(178553602247/2000000000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (1/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-102166708139509/200000000000000 : ℚ), (-17/10 : ℚ), (-18702195556071/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (253291351025781/200000000000000 : ℚ), (27/10 : ℚ), (239559343685523/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(13823827780589/298000000000000 : ℚ), (-314252171243173/725000000000000 : ℚ), (-2420198876869/1929687500000 : ℚ)]
          pairSlope := ![(18168357335683/279375000000000 : ℚ), (13227055720767/11328125000000 : ℚ), (4349886376869/1929687500000 : ℚ)]
          pairLower := ![(-747/2776 : ℚ), (883/1728 : ℚ), (963/1210 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (229/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2750322875891/10000000000000 : ℚ),(687580718973/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4690580574551/10000000000000 : ℚ),(586322571819/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1109071035581/2500000000000 : ℚ),(177451365693/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(144445189313/5000000000000 : ℚ),(288890378627/10000000000000 : ℚ)⟩, ⟨(1632021240291/10000000000000 : ℚ),(408005310073/2500000000000 : ℚ)⟩, ⟨(5398467303807/10000000000000 : ℚ),(42175525811/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-41142313884921/80000000000000 : ℚ), (-7/4 : ℚ), (-37594986489841/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (100920519076553/80000000000000 : ℚ), (11/4 : ℚ), (95292835949993/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(261674096744747/5960000000000000 : ℚ), (-4418398385462851/10150000000000000 : ℚ), (-39650027722017/30875000000000 : ℚ)]
          pairSlope := ![(139961545190213/2235000000000000 : ℚ), (46020893363811/39648437500000 : ℚ), (70525027722017/30875000000000 : ℚ)]
          pairLower := ![(-747/2776 : ℚ), (883/1728 : ℚ), (963/1210 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (229/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(671339044461/2500000000000 : ℚ),(537071235569/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(4587296321661/10000000000000 : ℚ),(2293648160831/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4331492543181/10000000000000 : ℚ),(2165746271591/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13526895639/500000000000 : ℚ),(270537912781/10000000000000 : ℚ)⟩, ⟨(789072048047/5000000000000 : ℚ),(315628819219/2000000000000 : ℚ)⟩, ⟨(5337188249783/10000000000000 : ℚ),(667148531223/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-102166708139509/200000000000000 : ℚ), (-17/10 : ℚ), (-65280024257667/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (253291351025781/200000000000000 : ℚ), (27/10 : ℚ), (7641859889979/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10034932671137803/252290000000000000 : ℚ), (-17401689420243/65000000000000 : ℚ), (-47160948431907/38593750000000 : ℚ)]
          pairSlope := ![(-39800473547757/6307250000000000 : ℚ), (19606745399337/22343750000000 : ℚ), (85754698431907/38593750000000 : ℚ)]
          pairLower := ![(-37/120 : ℚ), (1045/2592 : ℚ), (877/1124 : ℚ)]
          pairUpper := ![(413/1388 : ℚ), (539/864 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1920000713459/10000000000000 : ℚ),(96000035673/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4690580574551/10000000000000 : ℚ),(586322571819/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(884474524303/2500000000000 : ℚ),(3537898097213/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(417210558413/10000000000000 : ℚ),(208605279207/5000000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(5117170196047/10000000000000 : ℚ),(319823137253/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(23686102171/625000000000 : ℚ),(378977634737/10000000000000 : ℚ)⟩, ⟨(2797065015503/10000000000000 : ℚ),(174816563469/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-41142313884921/80000000000000 : ℚ), (-7/4 : ℚ), (-5214194472989/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (100920519076553/80000000000000 : ℚ), (11/4 : ℚ), (75491108759429/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(9453461339252953/252290000000000000 : ℚ), (-138635286108543/520000000000000 : ℚ), (-772305436719827/617500000000000 : ℚ)]
          pairSlope := ![(-19094045256981/3153625000000000 : ℚ), (154666640448657/178750000000000 : ℚ), (1389805436719827/617500000000000 : ℚ)]
          pairLower := ![(-37/120 : ℚ), (1045/2592 : ℚ), (877/1124 : ℚ)]
          pairUpper := ![(413/1388 : ℚ), (539/864 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93110615589/500000000000 : ℚ),(1862212311781/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(4587296321661/10000000000000 : ℚ),(2293648160831/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3431414034519/10000000000000 : ℚ),(85785350863/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(196687300109/5000000000000 : ℚ),(393374600219/10000000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(1263518294733/2500000000000 : ℚ),(5054073178933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(22293159721/625000000000 : ℚ),(356690555537/10000000000000 : ℚ)⟩, ⟨(341480827729/1250000000000 : ℚ),(2731846621833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-6752388102339/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (45787884632001/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-97248194952027/1052500000000000 : ℚ), (0 : ℚ), (-2536628401918677/2918281250000000 : ℚ)]
          pairSlope := ![(-82819189130713/126300000000000 : ℚ), (8713537882641/40820312500000 : ℚ), (125859063424720213/70038750000000000 : ℚ)]
          pairLower := ![(-81/119 : ℚ), (0 : ℚ), (81/119 : ℚ)]
          pairUpper := ![(-3/20 : ℚ), (1045/2592 : ℚ), (2001/2248 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198599650067/10000000000000 : ℚ),(49649912517/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847923789481/10000000000000 : ℚ),(423961894741/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3539425334951/10000000000000 : ℚ),(442428166869/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(3539425334951/10000000000000 : ℚ),(442428166869/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(3651632931609/5000000000000 : ℚ),(7303265863219/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-2585756336167/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (3469689241689/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-95970744638371/1052500000000000 : ℚ), (0 : ℚ), (-10320234364519301/11673125000000000 : ℚ)]
          pairSlope := ![(-406714405648943/631500000000000 : ℚ), (756965180907/3710937500000 : ℚ), (15837074032438939/8754843750000000 : ℚ)]
          pairLower := ![(-81/119 : ℚ), (0 : ℚ), (81/119 : ℚ)]
          pairUpper := ![(-3/20 : ℚ), (1045/2592 : ℚ), (2001/2248 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184696881153/10000000000000 : ℚ),(92348440577/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(788565736747/10000000000000 : ℚ),(197141434187/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(138879981319/400000000000 : ℚ),(216999970811/625000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(138879981319/400000000000 : ℚ),(216999970811/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(7260886528983/10000000000000 : ℚ),(907610816123/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-15722746494511/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (77959557940977/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(51209643316421/18897500000000000 : ℚ), (0 : ℚ), (-25600474518761/19000000000000 : ℚ)]
          pairSlope := ![(-153490975326843/472437500000000 : ℚ), (8713537882641/40820312500000 : ℚ), (44600474518761/19000000000000 : ℚ)]
          pairLower := ![(-62/119 : ℚ), (0 : ℚ), (100/119 : ℚ)]
          pairUpper := ![(1/120 : ℚ), (1045/2592 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(343962234447/2000000000000 : ℚ),(429952793059/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-6115841549969/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (30003849833903/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(198235883813261/75590000000000000 : ℚ), (0 : ℚ), (-262447706960781/190000000000000 : ℚ)]
          pairSlope := ![(-594273304073379/1889750000000000 : ℚ), (756965180907/3710937500000 : ℚ), (452447706960781/190000000000000 : ℚ)]
          pairLower := ![(-62/119 : ℚ), (0 : ℚ), (100/119 : ℚ)]
          pairUpper := ![(1/120 : ℚ), (1045/2592 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(832325128749/5000000000000 : ℚ),(1664650257499/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 0 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-35103766522017/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (129270704486463/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(130682025239247/8198800000000000 : ℚ), (-935936086888759/6365000000000000 : ℚ), (-33512385994056531/31967500000000000 : ℚ)]
            pairSlope := ![(-721824651260713/6405312500000000 : ℚ), (124047961691499/198906250000000 : ℚ), (224411948057240613/111886250000000000 : ℚ)]
            pairLower := ![(-1177/3464 : ℚ), (1531/5184 : ℚ), (791/1038 : ℚ)]
            pairUpper := ![(3/26 : ℚ), (701/1296 : ℚ), (1029/1124 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(516231860617/5000000000000 : ℚ),(206492744247/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1196950967467/5000000000000 : ℚ),(478780386987/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(271147852389/5000000000000 : ℚ),(542295704779/10000000000000 : ℚ)⟩, ⟨(185698133473/5000000000000 : ℚ),(371396266947/10000000000000 : ℚ)⟩, ⟨(4801132050239/10000000000000 : ℚ),(15003537657/31250000000 : ℚ)⟩]
            upperPowers := ![⟨(2936292719/1000000000000 : ℚ),(29362927191/10000000000000 : ℚ)⟩, ⟨(15222820673/80000000000 : ℚ),(951426292063/5000000000000 : ℚ)⟩, ⟨(7878662039573/10000000000000 : ℚ),(3939331019787/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-2771859761193/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (50497218727043/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3073015511108841/204970000000000000 : ℚ), (-369065690683051/2546000000000000 : ℚ), (-136788644139793877/127870000000000000 : ℚ)]
            pairSlope := ![(-685956561432103/6405312500000000 : ℚ), (30290951602503/49726562500000 : ℚ), (113302859567229363/55943125000000000 : ℚ)]
            pairLower := ![(-1177/3464 : ℚ), (1531/5184 : ℚ), (791/1038 : ℚ)]
            pairUpper := ![(3/26 : ℚ), (701/1296 : ℚ), (1029/1124 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98994991471/1000000000000 : ℚ),(989949914711/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(573832030989/2500000000000 : ℚ),(2295328123957/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(128450589669/2500000000000 : ℚ),(513802358677/10000000000000 : ℚ)⟩, ⟨(87356062977/2500000000000 : ℚ),(349424251909/10000000000000 : ℚ)⟩, ⟨(148010535241/312500000000 : ℚ),(4736337127713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3294706681/1250000000000 : ℚ),(26357653449/10000000000000 : ℚ)⟩, ⟨(11532960711/62500000000 : ℚ),(1845273713761/10000000000000 : ℚ)⟩, ⟨(392197597569/500000000000 : ℚ),(7843951951381/10000000000000 : ℚ)⟩] }
        )
        (.split 2 (-7/16 : ℚ)
          (.cell
            { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-14631871176357/200000000000000 : ℚ)]
              slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (74508694102647/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-30703344480623343/2526970000000000000 : ℚ), (-966855372072867/19610000000000000 : ℚ), (-74518068939403059/76190000000000000 : ℚ)]
              pairSlope := ![(-33791408618879387/157935625000000000 : ℚ), (9837045228339/30640625000000 : ℚ), (18293627801767941/9523750000000000 : ℚ)]
              pairLower := ![(-87/238 : ℚ), (3/16 : ℚ), (705/952 : ℚ)]
              pairUpper := ![(-409/6928 : ℚ), (3905/10368 : ℚ), (3715/4152 : ℚ)]
              anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107587288061/2500000000000 : ℚ),(86069830449/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137979063153/1000000000000 : ℚ),(1379790631531/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(41288035109/625000000000 : ℚ),(132121712349/2000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(4444171963343/10000000000000 : ℚ),(277760747709/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(4808522563/10000000000000 : ℚ),(1202130641/2500000000000 : ℚ)⟩, ⟨(716143961227/10000000000000 : ℚ),(179035990307/2500000000000 : ℚ)⟩, ⟨(7406175137153/10000000000000 : ℚ),(3703087568577/5000000000000 : ℚ)⟩] }
            { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1136787713661/16000000000000 : ℚ)]
              slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (28637576390511/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-14658351379452639/1263485000000000000 : ℚ), (-233666832656141/4902500000000000 : ℚ), (-75944014251495461/76190000000000000 : ℚ)]
              pairSlope := ![(-16076843465488211/78967812500000000 : ℚ), (5891186761479/19150390625000 : ℚ), (9224562335340639/4761875000000000 : ℚ)]
              pairLower := ![(-87/238 : ℚ), (3/16 : ℚ), (705/952 : ℚ)]
              pairUpper := ![(-409/6928 : ℚ), (3905/10368 : ℚ), (3715/4152 : ℚ)]
              anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20299780601/500000000000 : ℚ),(405995612021/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5206832071/40000000000 : ℚ),(1301708017751/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(628190425409/10000000000000 : ℚ),(62819042541/1000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(437792647627/1000000000000 : ℚ),(4377926476271/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4174144023/10000000000000 : ℚ),(521768003/1250000000000 : ℚ)⟩, ⟨(136403851207/2000000000000 : ℚ),(170504814009/2500000000000 : ℚ)⟩, ⟨(29460427377/40000000000 : ℚ),(7365106844251/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-27906600624941/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (111881827157157/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(1401734118227393/295850000000000000 : ℚ), (-498605441792669/4580000000000000 : ℚ), (-717625097134761233/681815000000000000 : ℚ)]
              pairSlope := ![(-1719841401293911/36981250000000000 : ℚ), (71964893776401/143125000000000 : ℚ), (21391929176772063/10653359375000000 : ℚ)]
              pairLower := ![(-99/476 : ℚ), (9/32 : ℚ), (1467/1904 : ℚ)]
              pairUpper := ![(137/1732 : ℚ), (1187/2592 : ℚ), (943/1038 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20519559283/250000000000 : ℚ),(820782371321/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414377137619/2000000000000 : ℚ),(64746427753/312500000000 : ℚ)⟩]
              lowerPowers := ![⟨(72052036011/5000000000000 : ℚ),(144104072023/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(4946073416161/10000000000000 : ℚ),(2473036708081/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(211883057/200000000000 : ℚ),(10594152851/10000000000000 : ℚ)⟩, ⟨(24279092203/200000000000 : ℚ),(1213954610151/10000000000000 : ℚ)⟩, ⟨(308680153281/400000000000 : ℚ),(3858501916013/5000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-10971074578769/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (43519268090463/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(2571961818972041/591700000000000000 : ℚ), (-9769157613173/91600000000000 : ℚ), (-366157810237067413/340907500000000000 : ℚ)]
              pairSlope := ![(-6383706999077219/147925000000000000 : ℚ), (3490970581683/7156250000000 : ℚ), (172810133083864101/85226875000000000 : ℚ)]
              pairLower := ![(-99/476 : ℚ), (9/32 : ℚ), (1467/1904 : ℚ)]
              pairUpper := ![(137/1732 : ℚ), (1187/2592 : ℚ), (943/1038 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195912046049/2500000000000 : ℚ),(783648184197/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(989074274783/5000000000000 : ℚ),(1978148549567/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(133222526371/10000000000000 : ℚ),(33305631593/2500000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(2441005293803/5000000000000 : ℚ),(4882010587607/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4666001487/5000000000000 : ℚ),(373280119/400000000000 : ℚ)⟩, ⟨(145932911733/1250000000000 : ℚ),(233492658773/2000000000000 : ℚ)⟩, ⟨(7680056815547/10000000000000 : ℚ),(1920014203887/2500000000000 : ℚ)⟩] }
          )
        )
      )
      (.split 0 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-10440463808659/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (165961754461251/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(9470160244870037/586790000000000000 : ℚ), (-935936086888759/6365000000000000 : ℚ), (-177172358241937/123500000000000 : ℚ)]
            pairSlope := ![(1362627549845367/73348750000000000 : ℚ), (124047961691499/198906250000000 : ℚ), (300672358241937/123500000000000 : ℚ)]
            pairLower := ![(-683/3464 : ℚ), (1531/5184 : ℚ), (1829/2076 : ℚ)]
            pairUpper := ![(37/156 : ℚ), (701/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1535362324801/10000000000000 : ℚ),(767681162401/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(768341455839/2500000000000 : ℚ),(3073365823357/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(124760071479/10000000000000 : ℚ),(3119001787/250000000000 : ℚ)⟩, ⟨(185698133473/5000000000000 : ℚ),(371396266947/10000000000000 : ℚ)⟩, ⟨(1775837287471/2500000000000 : ℚ),(1420669829977/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(15222820673/80000000000 : ℚ),(951426292063/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-20761978947231/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (13061611589279/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(877853952242661/58679000000000000 : ℚ), (-369065690683051/2546000000000000 : ℚ), (-454568993672647/308750000000000 : ℚ)]
            pairSlope := ![(160757669893119/9168593750000000 : ℚ), (30290951602503/49726562500000 : ℚ), (763318993672647/308750000000000 : ℚ)]
            pairLower := ![(-683/3464 : ℚ), (1531/5184 : ℚ), (1829/2076 : ℚ)]
            pairUpper := ![(37/156 : ℚ), (701/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482998496229/10000000000000 : ℚ),(148299849623/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371068511059/1250000000000 : ℚ),(2968548088473/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(115031757701/10000000000000 : ℚ),(57515878851/5000000000000 : ℚ)⟩, ⟨(87356062977/2500000000000 : ℚ),(349424251909/10000000000000 : ℚ)⟩, ⟨(7058500987773/10000000000000 : ℚ),(3529250493887/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(11532960711/62500000000 : ℚ),(1845273713761/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-33164148607741/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (124726229372223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6632534233957173/437586250000000000 : ℚ), (-131439415203/2000000000000 : ℚ), (-43576343510257/30875000000000 : ℚ)]
            pairSlope := ![(-588160369714869/27349140625000000 : ℚ), (63843001929/156250000000 : ℚ), (74451343510257/30875000000000 : ℚ)]
            pairLower := ![(-449/1904 : ℚ), (3/16 : ℚ), (1657/1904 : ℚ)]
            pairUpper := ![(327/1732 : ℚ), (1187/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6096350847/62500000000 : ℚ),(975416135521/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1154872494187/5000000000000 : ℚ),(18477959907/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(202285322303/10000000000000 : ℚ),(3160708161/156250000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1717948072371/2500000000000 : ℚ),(1374358457897/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(110968479527/10000000000000 : ℚ),(13871059941/1250000000000 : ℚ)⟩, ⟨(24279092203/200000000000 : ℚ),(1213954610151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-13079744672397/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (48670746722807/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(767823690564723/54698281250000000 : ℚ), (-224240519155561/3505000000000000 : ℚ), (-223543226142121/154375000000000 : ℚ)]
            pairSlope := ![(-4436204286973851/218793125000000000 : ℚ), (86450461155981/219062500000000 : ℚ), (377918226142121/154375000000000 : ℚ)]
            pairLower := ![(-449/1904 : ℚ), (3/16 : ℚ), (1657/1904 : ℚ)]
            pairUpper := ![(327/1732 : ℚ), (1187/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(467133738299/5000000000000 : ℚ),(934267476599/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1106153334609/5000000000000 : ℚ),(2212306669219/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23523576637/1250000000000 : ℚ),(188188613097/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(42651353669/62500000000 : ℚ),(6824216587041/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(102093861083/10000000000000 : ℚ),(25523465271/2500000000000 : ℚ)⟩, ⟨(145932911733/1250000000000 : ℚ),(233492658773/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-5/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/2 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-506846061937/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (-8967695642793/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-71277516230469/151000000000000 : ℚ), (21024021201273/1174000000000000 : ℚ), (-158726242985807709/965390000000000000 : ℚ)]
        pairSlope := ![(-222277516230469/151000000000000 : ℚ), (-6864114006549/183437500000000 : ℚ), (3968436712536387/4826950000000000 : ℚ)]
        pairLower := ![(-1 : ℚ), (-43/162 : ℚ), (43/195 : ℚ)]
        pairUpper := ![(-87/238 : ℚ), (3/16 : ℚ), (705/952 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7453618557/5000000000000 : ℚ),(2981447423/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166068437829/10000000000000 : ℚ),(16606843783/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(41288035109/625000000000 : ℚ),(132121712349/2000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(4444171963343/10000000000000 : ℚ),(277760747709/625000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-185003820929/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (-3238659453447/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-36024533937621/75500000000000 : ℚ), (97770599018407/5870000000000000 : ℚ), (-157703491154555531/965390000000000000 : ℚ)]
        pairSlope := ![(-111524533937621/75500000000000 : ℚ), (-12989555496513/366875000000000 : ℚ), (306121241553309/377105468750000 : ℚ)]
        pairLower := ![(-1 : ℚ), (-43/162 : ℚ), (43/195 : ℚ)]
        pairUpper := ![(-87/238 : ℚ), (3/16 : ℚ), (705/952 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3303639659/2500000000000 : ℚ),(13214558637/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73605896669/5000000000000 : ℚ),(147211793339/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(628190425409/10000000000000 : ℚ),(62819042541/1000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(437792647627/1000000000000 : ℚ),(4377926476271/10000000000000 : ℚ)⟩] }
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-34752916799221/200000000000000 : ℚ), (-17/10 : ℚ), (-20136816535267/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-128455701024501/200000000000000 : ℚ), (27/10 : ℚ), (-91102622671593/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-985968925900387/1215625000000000 : ℚ), (-1909210383867/31109375000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-2201593925900387/1215625000000000 : ℚ), (-14197817297673/31109375000000 : ℚ), (15032954857401/31531250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/81 : ℚ), (0 : ℚ)]
          pairUpper := ![(-2551/4496 : ℚ), (-761/5184 : ℚ), (1009/1560 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592259309859/10000000000000 : ℚ),(29612965493/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1687085605029/10000000000000 : ℚ),(168708560503/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(541286542793/2500000000000 : ℚ),(2165146171173/10000000000000 : ℚ)⟩, ⟨(56252663749/10000000000000 : ℚ),(45002131/8000000000 : ℚ)⟩, ⟨(3083683047671/10000000000000 : ℚ),(385460380959/1250000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-13718227955877/80000000000000 : ℚ), (-7/4 : ℚ), (-1573760593067/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-50169519381421/80000000000000 : ℚ), (11/4 : ℚ), (-35223178162601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-250741561364311/303906250000000 : ℚ), (-1193149030689587/19910000000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-554647811364311/303906250000000 : ℚ), (-137828020460391/311093750000000 : ℚ), (58835936834259/126125000000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/81 : ℚ), (0 : ℚ)]
          pairUpper := ![(-2551/4496 : ℚ), (-761/5184 : ℚ), (1009/1560 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112411470933/2000000000000 : ℚ),(281028677333/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(320210710569/2000000000000 : ℚ),(800526776423/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(84186299579/400000000000 : ℚ),(526164372369/2500000000000 : ℚ)⟩, ⟨(51106845523/10000000000000 : ℚ),(12776711381/2500000000000 : ℚ)⟩, ⟨(3017227529961/10000000000000 : ℚ),(1508613764981/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-5574341737679/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-40581231334407/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3606526506987637/9155000000000000 : ℚ), (-6966734864039/1163750000000000 : ℚ), (-1214555202431/22109375000000 : ℚ)]
          pairSlope := ![(-679436261979657/572187500000000 : ℚ), (-31257547495857/145468750000000 : ℚ), (10680444992211/17687500000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-251/648 : ℚ), (3/32 : ℚ)]
          pairUpper := ![(-911/2248 : ℚ), (-73/2592 : ℚ), (41/60 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163951227577/10000000000000 : ℚ),(81975613789/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75150428397/1000000000000 : ℚ),(751504283971/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(872669081373/10000000000000 : ℚ),(436334540687/5000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(715382039979/2000000000000 : ℚ),(447113774987/1250000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-2127070424539/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-15321218353859/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1449279846672163/3662000000000000 : ℚ), (-7604176191/1330000000000 : ℚ), (-15304125523079/283000000000000 : ℚ)]
          pairSlope := ![(-676566732585439/572187500000000 : ℚ), (-2129496134373/10390625000000 : ℚ), (5241846018069/8843750000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-251/648 : ℚ), (3/32 : ℚ)]
          pairUpper := ![(-911/2248 : ℚ), (-73/2592 : ℚ), (41/60 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151933601751/10000000000000 : ℚ),(18991700219/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174104754021/2500000000000 : ℚ),(139283803217/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(83413374829/1000000000000 : ℚ),(834133748291/10000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(701890982841/2000000000000 : ℚ),(1754727457103/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-54773998769/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (2209371377391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-459538183133870269/2641510000000000000 : ℚ), (21024021201273/1174000000000000 : ℚ), (-70537377377871757/96539000000000000 : ℚ)]
          pairSlope := ![(-135954731277036763/165094375000000000 : ℚ), (-6864114006549/183437500000000 : ℚ), (19660060087384899/12067375000000000 : ℚ)]
          pairLower := ![(-205/281 : ℚ), (-43/162 : ℚ), (119/195 : ℚ)]
          pairUpper := ![(-449/1904 : ℚ), (3/16 : ℚ), (1657/1904 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(805499981/5000000000000 : ℚ),(1610999963/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20457142383/5000000000000 : ℚ),(40914284767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(213401941101/500000000000 : ℚ),(4268038822021/10000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(527124668309/2000000000000 : ℚ),(1317811670773/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(202285322303/10000000000000 : ℚ),(3160708161/156250000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1717948072371/2500000000000 : ℚ),(1374358457897/2000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-19186006837/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (765700045187/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-228308216216838149/1320755000000000000 : ℚ), (97770599018407/5870000000000000 : ℚ), (-715366212539819871/965390000000000000 : ℚ)]
          pairSlope := ![(-26838695095702259/33018875000000000 : ℚ), (-12989555496513/366875000000000 : ℚ), (9868807583506599/6033687500000000 : ℚ)]
          pairLower := ![(-205/281 : ℚ), (-43/162 : ℚ), (119/195 : ℚ)]
          pairUpper := ![(-449/1904 : ℚ), (3/16 : ℚ), (1657/1904 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(685214529/5000000000000 : ℚ),(1370429059/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8701136877/2500000000000 : ℚ),(34804547509/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4201271405001/10000000000000 : ℚ),(2100635702501/5000000000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(1285668391881/5000000000000 : ℚ),(2571336783763/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23523576637/1250000000000 : ℚ),(188188613097/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(42651353669/62500000000 : ℚ),(6824216587041/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-1251771212131/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (15845437363419/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-65918055766403097/1306030000000000000 : ℚ), (21024021201273/1174000000000000 : ℚ), (-6048737230307/4750000000000 : ℚ)]
          pairSlope := ![(-81267686927202783/163253750000000000 : ℚ), (-6864114006549/183437500000000 : ℚ), (10798737230307/4750000000000 : ℚ)]
          pairLower := ![(-167/281 : ℚ), (-43/162 : ℚ), (157/195 : ℚ)]
          pairUpper := ![(-101/952 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7363360071/2000000000000 : ℚ),(9204200089/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9169813289/312500000000 : ℚ),(293434025249/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(613433397779/2500000000000 : ℚ),(2453733591117/10000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩, ⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-464623162721/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (5819155070993/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-32262207183355541/653015000000000000 : ℚ), (97770599018407/5870000000000000 : ℚ), (-99121249522193/76000000000000 : ℚ)]
          pairSlope := ![(-39621740803364867/81626875000000000 : ℚ), (-12989555496513/366875000000000 : ℚ), (175121249522193/76000000000000 : ℚ)]
          pairLower := ![(-167/281 : ℚ), (-43/162 : ℚ), (157/195 : ℚ)]
          pairUpper := ![(-101/952 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8296842191/2500000000000 : ℚ),(6637473753/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264507048681/10000000000000 : ℚ),(132253524341/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2390715602673/10000000000000 : ℚ),(1195357801337/5000000000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩, ⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (7/8 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-809390339031/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (-2408258979783/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-182616409984192829/770780000000000000 : ℚ), (-60062907342187/9590000000000000 : ℚ), (-72988703580271573/116470000000000000 : ℚ)]
            pairSlope := ![(-143041764847697903/154156000000000000 : ℚ), (-67338789939189/299687500000000 : ℚ), (4340143741876143/2911750000000000 : ℚ)]
            pairLower := ![(-453/605 : ℚ), (-43/108 : ℚ), (195/347 : ℚ)]
            pairUpper := ![(-83/281 : ℚ), (-73/2592 : ℚ), (101/120 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4761119641/2000000000000 : ℚ),(11902799103/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55746735643/2500000000000 : ℚ),(222986942573/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(572315682953/1250000000000 : ℚ),(36628203709/80000000000 : ℚ)⟩, ⟨(415997475009/5000000000000 : ℚ),(831994950019/10000000000000 : ℚ)⟩, ⟨(105480911267/500000000000 : ℚ),(2109618225341/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(371538467721/10000000000000 : ℚ),(185769233861/5000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(6278824509563/10000000000000 : ℚ),(1569706127391/2500000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-298007447903/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (-4386540030609/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-36422383417979453/154156000000000000 : ℚ), (-7179952325741/1198750000000000 : ℚ), (-36914007708943409/58235000000000000 : ℚ)]
            pairSlope := ![(-28310627131872437/30831200000000000 : ℚ), (-16078657750983/74921875000000 : ℚ), (217321666183557/145587500000000 : ℚ)]
            pairLower := ![(-453/605 : ℚ), (-43/108 : ℚ), (195/347 : ℚ)]
            pairUpper := ![(-83/281 : ℚ), (-73/2592 : ℚ), (101/120 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21286246277/10000000000000 : ℚ),(10643123139/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199388183209/10000000000000 : ℚ),(19938818321/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4512765590229/10000000000000 : ℚ),(451276559023/1000000000000 : ℚ)⟩, ⟨(794553097863/10000000000000 : ℚ),(99319137233/1250000000000 : ℚ)⟩, ⟨(409938890381/2000000000000 : ℚ),(1024847225953/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(87390129511/2500000000000 : ℚ),(69912103609/2000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(1244988520289/2000000000000 : ℚ),(3112471300723/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-9606414631/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (-29533876371/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-76730464392641451/744013750000000000 : ℚ), (-60062907342187/9590000000000000 : ℚ), (-48939391791557/40000000000000 : ℚ)]
            pairSlope := ![(-45608363949014647/74401375000000000 : ℚ), (-67338789939189/299687500000000 : ℚ), (88939391791557/40000000000000 : ℚ)]
            pairLower := ![(-377/605 : ℚ), (-43/108 : ℚ), (271/347 : ℚ)]
            pairUpper := ![(-417/2248 : ℚ), (-73/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56508321/2000000000000 : ℚ),(141270803/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(427284091/312500000000 : ℚ),(13673090913/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(557714748891/2000000000000 : ℚ),(348571718057/1250000000000 : ℚ)⟩, ⟨(415997475009/5000000000000 : ℚ),(831994950019/10000000000000 : ℚ)⟩, ⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-3258151173/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (-247770825401/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-604645499510508483/5952110000000000000 : ℚ), (-7179952325741/1198750000000000 : ℚ), (-951716223133601/760000000000000 : ℚ)]
            pairSlope := ![(-89291385744670373/148802750000000000 : ℚ), (-16078657750983/74921875000000 : ℚ), (1711716223133601/760000000000000 : ℚ)]
            pairLower := ![(-377/605 : ℚ), (-43/108 : ℚ), (271/347 : ℚ)]
            pairUpper := ![(-417/2248 : ℚ), (-73/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116362541/5000000000000 : ℚ),(232725083/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2252462049/2000000000000 : ℚ),(5631155123/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1361699998887/5000000000000 : ℚ),(108935999911/400000000000 : ℚ)⟩, ⟨(794553097863/10000000000000 : ℚ),(99319137233/1250000000000 : ℚ)⟩, ⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-5785663769327/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (-41543184493737/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-494153526866392643/1600715000000000000 : ℚ), (-3370400881393/26708984375000 : ℚ), (-1730534741659/2500000000000 : ℚ)]
            pairSlope := ![(-1661731900487109/1600715000000000 : ℚ), (-1931341886757/3338623046875 : ℚ), (4230534741659/2500000000000 : ℚ)]
            pairLower := ![(-62/81 : ℚ), (-43/81 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(-3457/9680 : ℚ), (-923/3456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170166581449/10000000000000 : ℚ),(3403331629/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153863646273/2000000000000 : ℚ),(384659115683/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4859012436997/10000000000000 : ℚ),(2429506218499/5000000000000 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(38770810267/625000000000 : ℚ),(620332964273/10000000000000 : ℚ)⟩, ⟨(283071086271/10000000000000 : ℚ),(4422985723/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-2209228933447/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (-15695209527679/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-494462297247674011/1600715000000000000 : ℚ), (-3394694947101307/27350000000000000 : ℚ), (-1756745553123/2500000000000 : ℚ)]
            pairSlope := ![(-41216103412946847/40017875000000000 : ℚ), (-120503612227023/213671875000000 : ℚ), (4256745553123/2500000000000 : ℚ)]
            pairLower := ![(-62/81 : ℚ), (-43/81 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(-3457/9680 : ℚ), (-923/3456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157802066673/10000000000000 : ℚ),(78901033337/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(356709307447/5000000000000 : ℚ),(142683722979/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(958900046897/2000000000000 : ℚ),(2397250117243/5000000000000 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(294602254119/5000000000000 : ℚ),(589204508239/10000000000000 : ℚ)⟩, ⟨(264988428651/10000000000000 : ℚ),(66247107163/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-74642077975883/200000000000000 : ℚ), (-17/10 : ℚ), (-698245231667/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (207867060019737/200000000000000 : ℚ), (27/10 : ℚ), (-2194382968371/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-703887904592800437/6008990000000000000 : ℚ), (-56585023378887/1628750000000000 : ℚ), (-6049244331/7812500000 : ℚ)]
            pairSlope := ![(-23089025272469607/37556187500000000 : ℚ), (-58861087471521/203593750000000 : ℚ), (13861744331/7812500000 : ℚ)]
            pairLower := ![(-1555/2592 : ℚ), (-251/648 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-1049/4840 : ℚ), (-235/1728 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20536624459/10000000000000 : ℚ),(1026831223/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(769878000073/2000000000000 : ℚ),(1924695000183/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101591804091/5000000000000 : ℚ),(203183608183/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2516851370811/10000000000000 : ℚ),(629212842703/2500000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(40267192451/2500000000000 : ℚ),(32213753961/2000000000000 : ℚ)⟩, ⟨(22881534151/5000000000000 : ℚ),(45763068303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-29883983261241/80000000000000 : ℚ), (-7/4 : ℚ), (-256382936163/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (82341777753037/80000000000000 : ℚ), (11/4 : ℚ), (-3986055752569/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-346731986881800067/3004495000000000000 : ℚ), (-54522846028047/1628750000000000 : ℚ), (-3566830227087/4531250000000 : ℚ)]
            pairSlope := ![(-11291499700912827/18778093750000000 : ℚ), (-7039398319371/25449218750000 : ℚ), (8098080227087/4531250000000 : ℚ)]
            pairLower := ![(-1555/2592 : ℚ), (-251/648 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-1049/4840 : ℚ), (-235/1728 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18313066867/10000000000000 : ℚ),(4578266717/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3742808079683/10000000000000 : ℚ),(935702019921/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181184352389/10000000000000 : ℚ),(18118435239/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2453365983883/10000000000000 : ℚ),(613341495971/2500000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(149213407429/10000000000000 : ℚ),(14921340743/1000000000000 : ℚ)⟩, ⟨(41418211487/10000000000000 : ℚ),(1294319109/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-363118021941/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (7269301611243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-470855558889629/3970000000000000 : ℚ), (1211832285277/401000000000000 : ℚ), (-9284493025236781/28832500000000000 : ℚ)]
          pairSlope := ![(-15868616207689/24812500000000 : ℚ), (657815715837/6265625000000 : ℚ), (763977053874279/720812500000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-73/2592 : ℚ), (11/30 : ℚ)]
          pairUpper := ![(-99/476 : ℚ), (9/32 : ℚ), (1467/1904 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(533997091/500000000000 : ℚ),(10679941821/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16827087063/1250000000000 : ℚ),(26923339301/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(72052036011/5000000000000 : ℚ),(144104072023/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(4946073416161/10000000000000 : ℚ),(2473036708081/5000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-131725671291/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (2609126329909/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-232201216343123/1985000000000000 : ℚ), (22698682484833/8020000000000000 : ℚ), (-18592126664052767/57665000000000000 : ℚ)]
          pairSlope := ![(-62179516467733/99250000000000 : ℚ), (24700945246353/250625000000000 : ℚ), (1516718376382041/1441625000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-73/2592 : ℚ), (11/30 : ℚ)]
          pairUpper := ![(-99/476 : ℚ), (9/32 : ℚ), (1467/1904 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9408976519/10000000000000 : ℚ),(235224413/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118596651359/10000000000000 : ℚ),(741229071/62500000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(133222526371/10000000000000 : ℚ),(33305631593/2500000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(2441005293803/5000000000000 : ℚ),(4882010587607/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-3952042197643/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (32679557920107/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-100401498857203/7370000000000000 : ℚ), (-483743802903/23600000000000 : ℚ), (-142934124148114419/334780000000000000 : ℚ)]
          pairSlope := ![(-31831329237421/115156250000000 : ℚ), (2243803419099/9218750000000 : ℚ), (20393590081441941/16739000000000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (469/5184 : ℚ), (343/780 : ℚ)]
          pairUpper := ![(-6/119 : ℚ), (3/8 : ℚ), (381/476 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116236535223/10000000000000 : ℚ),(14529566903/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15129424963/250000000000 : ℚ),(605176998521/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(108802455509/1000000000000 : ℚ),(1088024555091/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(785184267/2500000000000 : ℚ),(3140737069/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(5482247800391/10000000000000 : ℚ),(685280975049/1250000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-1498454995391/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (12259650968851/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19318634224247/1474000000000000 : ℚ), (-72451102955663/3687500000000000 : ℚ), (-17963806129605911/41847500000000000 : ℚ)]
          pairSlope := ![(-61103234311679/230312500000000 : ℚ), (6686381443131/28808593750000 : ℚ), (2539397203870527/2092375000000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (469/5184 : ℚ), (343/780 : ℚ)]
          pairUpper := ![(-6/119 : ℚ), (3/8 : ℚ), (381/476 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107032499669/10000000000000 : ℚ),(10703249967/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27862843111/500000000000 : ℚ),(557256862221/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(1044236027167/10000000000000 : ℚ),(32632375849/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(27049659/100000000000 : ℚ),(2704965901/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(5421563678743/10000000000000 : ℚ),(677695459843/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-441241240761/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (-8218208768121/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2455438793221199/17170000000000000 : ℚ), (123068227896161/17330000000000000 : ℚ), (-1081928869746381/8305000000000000 : ℚ)]
          pairSlope := ![(-728209473338923/1073125000000000 : ℚ), (-16697823377301/270781250000000 : ℚ), (31263628142409/41525000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-79/324 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-1093/4496 : ℚ), (469/5184 : ℚ), (1123/1560 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(259553671/200000000000 : ℚ),(12977683551/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152189051261/10000000000000 : ℚ),(76094525631/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(219605604959/10000000000000 : ℚ),(1372535031/62500000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(4117076401287/10000000000000 : ℚ),(514634550161/1250000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-160644515959/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (-2960375347831/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2426204941496141/17170000000000000 : ℚ), (22763186393011/3466000000000000 : ℚ), (-2144241766832861/16610000000000000 : ℚ)]
          pairSlope := ![(-357037799651023/536562500000000 : ℚ), (-15615737444511/270781250000000 : ℚ), (154042013294871/207625000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-79/324 : ℚ), (3/16 : ℚ)]
          pairUpper := ![(-1093/4496 : ℚ), (469/5184 : ℚ), (1123/1560 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11474608281/10000000000000 : ℚ),(5737304141/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13456251581/1000000000000 : ℚ),(134562515811/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(10230647417/500000000000 : ℚ),(204612948341/10000000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(1012492215663/2500000000000 : ℚ),(4049968862653/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-91504197409/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (610410666501/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26315673286953/1145000000000000 : ℚ), (24459923505381/4010000000000000 : ℚ), (-1344508505503253/5930000000000000 : ℚ)]
          pairSlope := ![(-42624509063193/143125000000000 : ℚ), (2042704302273/50125000000000 : ℚ), (170836610049027/185312500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-65/648 : ℚ), (9/32 : ℚ)]
          pairUpper := ![(-91/1124 : ℚ), (271/1296 : ℚ), (59/78 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1345649961/5000000000000 : ℚ),(2691299923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56519506157/10000000000000 : ℚ),(28259753079/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11280873233/10000000000000 : ℚ),(5640436617/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(2352962515061/5000000000000 : ℚ),(4705925030123/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-6471550097/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (1067847478159/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-202985131847/9160000000000 : ℚ), (2243716691849/401000000000000 : ℚ), (-335123965297177/1482500000000000 : ℚ)]
          pairSlope := ![(-286536151369457/1001875000000000 : ℚ), (75993344073/2005000000000 : ℚ), (169072727094297/185312500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-65/648 : ℚ), (9/32 : ℚ)]
          pairUpper := ![(-91/1124 : ℚ), (271/1296 : ℚ), (59/78 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231126789/1000000000000 : ℚ),(2311267891/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24269260867/5000000000000 : ℚ),(9707704347/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1989694817/2000000000000 : ℚ),(4974237043/5000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(4640693379627/10000000000000 : ℚ),(1160173344907/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-750690144143/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (31635756732681/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7989397590949393/333881000000000000 : ℚ), (1211832285277/401000000000000 : ℚ), (-12499014785562957/14416250000000000 : ℚ)]
          pairSlope := ![(-14314559551650813/52168906250000000 : ℚ), (657815715837/6265625000000 : ℚ), (322967889374781/180203125000000 : ℚ)]
          pairLower := ![(-911/2248 : ℚ), (-73/2592 : ℚ), (41/60 : ℚ)]
          pairUpper := ![(-355/3808 : ℚ), (9/32 : ℚ), (3371/3808 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110395609431/10000000000000 : ℚ),(13799451179/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(585847346901/10000000000000 : ℚ),(292923673451/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(872669081373/10000000000000 : ℚ),(436334540687/5000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(715382039979/2000000000000 : ℚ),(447113774987/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(16509534039/10000000000000 : ℚ),(412738351/250000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(7195598036027/10000000000000 : ℚ),(1798899509007/2500000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1421798997553/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (11856745963777/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-76850774996118157/3338810000000000000 : ℚ), (22698682484833/8020000000000000 : ℚ), (-50848221109178837/57665000000000000 : ℚ)]
          pairSlope := ![(-13701147638255161/52168906250000000 : ℚ), (24700945246353/250625000000000 : ℚ), (650172190901961/360406250000000 : ℚ)]
          pairLower := ![(-911/2248 : ℚ), (-73/2592 : ℚ), (41/60 : ℚ)]
          pairUpper := ![(-355/3808 : ℚ), (9/32 : ℚ), (3371/3808 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25389267813/2500000000000 : ℚ),(101557071253/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538942998353/10000000000000 : ℚ),(269471499177/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(83413374829/1000000000000 : ℚ),(834133748291/10000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(701890982841/2000000000000 : ℚ),(1754727457103/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3665653373/2500000000000 : ℚ),(14662613493/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(7151876151751/10000000000000 : ℚ),(893984518969/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-11778092943553/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (64995032913021/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3093297575355561/782405000000000000 : ℚ), (-483743802903/23600000000000 : ℚ), (-318107273587778673/334780000000000000 : ℚ)]
          pairSlope := ![(-3622086081815523/48900312500000000 : ℚ), (2243803419099/9218750000000 : ℚ), (15834026301561741/8369500000000000 : ℚ)]
          pairLower := ![(-1093/4496 : ℚ), (469/5184 : ℚ), (1123/1560 : ℚ)]
          pairUpper := ![(47/952 : ℚ), (3/8 : ℚ), (857/952 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173207249169/5000000000000 : ℚ),(346414498339/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1203611720611/10000000000000 : ℚ),(300902930153/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(219605604959/10000000000000 : ℚ),(1372535031/62500000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(4117076401287/10000000000000 : ℚ),(514634550161/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(593436769/2000000000000 : ℚ),(1483591923/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1882211693597/2500000000000 : ℚ),(7528846774389/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-4557005768557/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (24880813254649/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(358542624873677/97800625000000000 : ℚ), (-72451102955663/3687500000000000 : ℚ), (-32404723454915049/33478000000000000 : ℚ)]
          pairSlope := ![(-6756689160800313/97800625000000000 : ℚ), (6686381443131/28808593750000 : ℚ), (1995286241450229/1046187500000000 : ℚ)]
          pairLower := ![(-1093/4496 : ℚ), (469/5184 : ℚ), (1123/1560 : ℚ)]
          pairUpper := ![(47/952 : ℚ), (3/8 : ℚ), (857/952 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(162750206019/5000000000000 : ℚ),(325500412039/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1130946057029/10000000000000 : ℚ),(113094605703/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10230647417/500000000000 : ℚ),(204612948341/10000000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(1012492215663/2500000000000 : ℚ),(4049968862653/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2552804173/10000000000000 : ℚ),(1276402087/5000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1872344075801/2500000000000 : ℚ),(1497875260641/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-9061085236837/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (55102163569893/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(433040159899953/169553000000000000 : ℚ), (1211832285277/401000000000000 : ℚ), (-1603381617827/1187500000000 : ℚ)]
          pairSlope := ![(-3103328674970993/26492656250000000 : ℚ), (657815715837/6265625000000 : ℚ), (2790881617827/1187500000000 : ℚ)]
          pairLower := ![(-83/281 : ℚ), (-73/2592 : ℚ), (101/120 : ℚ)]
          pairUpper := ![(41/1904 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66625626741/2500000000000 : ℚ),(53300501393/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1020410436479/10000000000000 : ℚ),(1594391307/15625000000 : ℚ)⟩]
          lowerPowers := ![⟨(371538467721/10000000000000 : ℚ),(185769233861/5000000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(6278824509563/10000000000000 : ℚ),(1569706127391/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-3488796634971/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (20991520285527/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4068479076279117/1695530000000000000 : ℚ), (22698682484833/8020000000000000 : ℚ), (-3287586097831/2375000000000 : ℚ)]
          pairSlope := ![(-5840119005491393/52985312500000000 : ℚ), (24700945246353/250625000000000 : ℚ), (5662586097831/2375000000000 : ℚ)]
          pairLower := ![(-83/281 : ℚ), (-73/2592 : ℚ), (101/120 : ℚ)]
          pairUpper := ![(41/1904 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249199759639/10000000000000 : ℚ),(6229993991/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477080006489/5000000000000 : ℚ),(954160012979/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(87390129511/2500000000000 : ℚ),(69912103609/2000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(1244988520289/2000000000000 : ℚ),(3112471300723/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-5267573486557/40000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (107879585361309/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(502867245097183/111543750000000000 : ℚ), (-950296244991981/19610000000000000 : ℚ), (-387586441738651/273125000000000 : ℚ)]
            pairSlope := ![(510283198820941/55771875000000000 : ℚ), (9742535496729/30640625000000 : ℚ), (660711441738651/273125000000000 : ℚ)]
            pairLower := ![(-337/2768 : ℚ), (1927/10368 : ℚ), (3027/3464 : ℚ)]
            pairUpper := ![(71/476 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(387321579893/5000000000000 : ℚ),(774643159787/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1997770099283/10000000000000 : ℚ),(499442524821/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(339431623/100000000000 : ℚ),(33943162301/10000000000000 : ℚ)⟩, ⟨(106366326493/10000000000000 : ℚ),(53183163247/5000000000000 : ℚ)⟩, ⟨(1389643009941/2000000000000 : ℚ),(3474107524853/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-10343262223529/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (41917560385107/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3642532548055321/892350000000000000 : ℚ), (-229599139281401/4902500000000000 : ℚ), (-159078054832317/109250000000000 : ℚ)]
            pairSlope := ![(470392481725229/55771875000000000 : ℚ), (46664284182093/153203125000000 : ℚ), (268328054832317/109250000000000 : ℚ)]
            pairLower := ![(-337/2768 : ℚ), (1927/10368 : ℚ), (3027/3464 : ℚ)]
            pairUpper := ![(71/476 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92350555567/1250000000000 : ℚ),(738804444537/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(476335913467/2500000000000 : ℚ),(1905343653869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30551004311/10000000000000 : ℚ),(3818875539/1250000000000 : ℚ)⟩, ⟨(48891515703/5000000000000 : ℚ),(97783031407/10000000000000 : ℚ)⟩, ⟨(3450761808127/5000000000000 : ℚ),(1380304723251/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-603863544827/8000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (75990038083893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6288064390772523/1528370000000000000 : ℚ), (-145960489582879/10450000000000000 : ℚ), (-37941784988191/27312500000000 : ℚ)]
            pairSlope := ![(-929251039991577/95523125000000000 : ℚ), (27956420061291/163281250000000 : ℚ), (65254284988191/27312500000000 : ℚ)]
            pairLower := ![(-41/281 : ℚ), (469/5184 : ℚ), (2683/3120 : ℚ)]
            pairUpper := ![(241/2076 : ℚ), (757/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(444017312371/10000000000000 : ℚ),(111004328093/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1407222927479/10000000000000 : ℚ),(35180573187/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27668101087/5000000000000 : ℚ),(2213448087/400000000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(6653626410861/10000000000000 : ℚ),(3326813205431/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14924582001/5000000000000 : ℚ),(29849164003/10000000000000 : ℚ)⟩, ⟨(180183237737/5000000000000 : ℚ),(14414659019/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-234714424813/3200000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (29223850213173/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5684887332048821/1528370000000000000 : ℚ), (-34620582354283/2612500000000000 : ℚ), (-38917016115061/27312500000000 : ℚ)]
            pairSlope := ![(-1710447461373057/191046250000000000 : ℚ), (1647113736933/10205078125000 : ℚ), (66229516115061/27312500000000 : ℚ)]
            pairLower := ![(-41/281 : ℚ), (469/5184 : ℚ), (2683/3120 : ℚ)]
            pairUpper := ![(241/2076 : ℚ), (757/2592 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8382658029/200000000000 : ℚ),(419132901451/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1328356827871/10000000000000 : ℚ),(41511150871/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(251294643/50000000000 : ℚ),(50258928601/10000000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(6603614558201/10000000000000 : ℚ),(3301807279101/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13401137437/5000000000000 : ℚ),(214418199/80000000000 : ℚ)⟩, ⟨(338857752739/10000000000000 : ℚ),(16942887637/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 3 (3/4 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-14113072301/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (188138004777/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-47186362741489323/1050670000000000000 : ℚ), (123068227896161/17330000000000000 : ℚ), (-5759093364274749/8305000000000000 : ℚ)]
        pairSlope := ![(-2837862879232131/8208359375000000 : ℚ), (-16697823377301/270781250000000 : ℚ), (4100934344403/2595312500000 : ℚ)]
        pairLower := ![(-563/1296 : ℚ), (-79/324 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-41/281 : ℚ), (469/5184 : ℚ), (2683/3120 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10377259/250000000000 : ℚ),(415090361/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17420185627/10000000000000 : ℚ),(4355046407/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(526391861771/5000000000000 : ℚ),(1052783723543/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(27668101087/5000000000000 : ℚ),(2213448087/400000000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(6653626410861/10000000000000 : ℚ),(3326813205431/5000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-4820867321/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (317928860007/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-45705491677624013/1050670000000000000 : ℚ), (22763186393011/3466000000000000 : ℚ), (-1167079266523457/1661000000000000 : ℚ)]
        pairSlope := ![(-546001489124757/1641671875000000 : ℚ), (-15615737444511/270781250000000 : ℚ), (82271381048259/51906250000000 : ℚ)]
        pairLower := ![(-563/1296 : ℚ), (-79/324 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-41/281 : ℚ), (469/5184 : ℚ), (2683/3120 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21521729/625000000000 : ℚ),(68869533/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7225655909/5000000000000 : ℚ),(14451311819/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6311234963/62500000000 : ℚ),(1009797594081/10000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(251294643/50000000000 : ℚ),(50258928601/10000000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(6603614558201/10000000000000 : ℚ),(3301807279101/5000000000000 : ℚ)⟩] }
    )
    (.split 0 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-3290594000347/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (29119965342381/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1234830205236761/3542635000000000000 : ℚ), (26676896413/79250000000000 : ℚ), (-44958403295513581/52250000000000000 : ℚ)]
          pairSlope := ![(-8668594316255797/88565875000000000 : ℚ), (1691816074929/24765625000000 : ℚ), (5818256473374033/3265625000000000 : ℚ)]
          pairLower := ![(-2487/9680 : ℚ), (-17/3456 : ℚ), (951/1388 : ℚ)]
          pairUpper := ![(1/281 : ℚ), (271/1296 : ℚ), (137/156 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96782176479/10000000000000 : ℚ),(604888603/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(539258617451/10000000000000 : ℚ),(134814654363/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(127476802001/5000000000000 : ℚ),(254953604003/10000000000000 : ℚ)⟩, ⟨(732779/1250000000000 : ℚ),(5862233/10000000000000 : ℚ)⟩, ⟨(1801382094279/5000000000000 : ℚ),(3602764188559/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(489241/2000000000000 : ℚ),(1223103/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(3521106168283/5000000000000 : ℚ),(7042212336567/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-248687141463/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (10887287445441/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2307115567414867/7085270000000000000 : ℚ), (6905342108943/22190000000000000 : ℚ), (-4571686451779273/5225000000000000 : ℚ)]
          pairSlope := ![(-8099151127487299/88565875000000000 : ℚ), (10951469010639/173359375000000 : ℚ), (2342113879673841/1306250000000000 : ℚ)]
          pairLower := ![(-2487/9680 : ℚ), (-17/3456 : ℚ), (951/1388 : ℚ)]
          pairUpper := ![(1/281 : ℚ), (271/1296 : ℚ), (137/156 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17763367247/2000000000000 : ℚ),(22204209059/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98975340413/2000000000000 : ℚ),(247438351033/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(238205166559/10000000000000 : ℚ),(1488782291/62500000000 : ℚ)⟩, ⟨(898849/2000000000000 : ℚ),(2247123/5000000000000 : ℚ)⟩, ⟨(3535292808087/10000000000000 : ℚ),(441911601011/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(92263/500000000000 : ℚ),(1845261/10000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(6996630101627/10000000000000 : ℚ),(1749157525407/2500000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-530407350759/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (9227958438717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-567967535308513/84361250000000000 : ℚ), (16293909178157/5870000000000000 : ℚ), (-23461405300748839/34210000000000000 : ℚ)]
            pairSlope := ![(-2789552485003383/21090312500000000 : ℚ), (1396895335101/183437500000000 : ℚ), (51434724209587/33408203125000 : ℚ)]
            pairLower := ![(-697/2592 : ℚ), (-65/648 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(-13/242 : ℚ), (109/864 : ℚ), (1103/1388 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15600216197/10000000000000 : ℚ),(7800108099/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34177623847/2000000000000 : ℚ),(42722029809/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(144173025651/5000000000000 : ℚ),(288346051303/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3726881319/10000000000000 : ℚ),(93172033/250000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(1344133278827/2500000000000 : ℚ),(5376533115309/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-193766899547/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (667091618149/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-534714117848877/84361250000000000 : ℚ), (182800567723/73375000000000 : ℚ), (-23755134956795577/34210000000000000 : ℚ)]
            pairSlope := ![(-522978936124491/4218062500000000 : ℚ), (159535241847/22929687500000 : ℚ), (412299429612731/267265625000000 : ℚ)]
            pairLower := ![(-697/2592 : ℚ), (-65/648 : ℚ), (41/64 : ℚ)]
            pairUpper := ![(-13/242 : ℚ), (109/864 : ℚ), (1103/1388 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13840492823/10000000000000 : ℚ),(1730061603/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151611731397/10000000000000 : ℚ),(75805865699/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27001873447/1000000000000 : ℚ),(270018734471/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(643994203/2000000000000 : ℚ),(402496377/1250000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(531510229461/1000000000000 : ℚ),(5315102294611/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-1191674293613/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (15362103616659/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-817759395155251/665817500000000000 : ℚ), (16293909178157/5870000000000000 : ℚ), (-53849204620604161/58915000000000000 : ℚ)]
            pairSlope := ![(-1782455228231139/20806796875000000 : ℚ), (1396895335101/183437500000000 : ℚ), (845787437986419/460273437500000 : ℚ)]
            pairLower := ![(-2351/10368 : ℚ), (-65/648 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(-7/484 : ℚ), (109/864 : ℚ), (599/694 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4381155491/1250000000000 : ℚ),(35049243929/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71120850077/2500000000000 : ℚ),(284483400309/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90986222347/5000000000000 : ℚ),(36394488939/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21563151/2000000000000 : ℚ),(26953939/2500000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(6720194614033/10000000000000 : ℚ),(3360097307017/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-441914015701/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (1127303078319/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-38009892882057/33290875000000000 : ℚ), (182800567723/73375000000000 : ℚ), (-27404187947533487/29457500000000000 : ℚ)]
            pairSlope := ![(-1655120477631357/20806796875000000 : ℚ), (159535241847/22929687500000 : ℚ), (851841321784807/460273437500000 : ℚ)]
            pairLower := ![(-2351/10368 : ℚ), (-65/648 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(-7/484 : ℚ), (109/864 : ℚ), (599/694 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15782643417/5000000000000 : ℚ),(6313057367/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16012827817/625000000000 : ℚ),(256205245073/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8447992429/500000000000 : ℚ),(168959848581/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(87235823/10000000000000 : ℚ),(5452239/625000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(6670912094747/10000000000000 : ℚ),(1667728023687/2500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell11111RightLower : Fin 4 → ℚ := Function.update cell1111RightLower 2 (-7/16 : ℚ)

private def cell111110Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-1609633314533/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (18563550384537/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-11602347169284393/1469342000000000000 : ℚ), (32196847414227/11740000000000000 : ℚ), (-808178687862319/617500000000000 : ℚ)]
        pairSlope := ![(-7713241202945223/45916937500000000 : ℚ), (-2473544080359/183437500000000 : ℚ), (1425678687862319/617500000000000 : ℚ)]
        pairLower := ![(-1543/4840 : ℚ), (-235/1728 : ℚ), (1141/1388 : ℚ)]
        pairUpper := ![(-219/4496 : ℚ), (469/5184 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11835539077/2500000000000 : ℚ),(47342156309/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68753890313/2000000000000 : ℚ),(171884725783/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2282840287/50000000000 : ℚ),(456568057401/10000000000000 : ℚ)⟩, ⟨(22881534151/5000000000000 : ℚ),(45763068303/10000000000000 : ℚ)⟩, ⟨(2945707942561/5000000000000 : ℚ),(5891415885123/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-600240241773/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (6849186623037/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-6874864477202947/918338750000000000 : ℚ), (7236004487133/2935000000000000 : ℚ), (-20702775429591/15437500000000 : ℚ)]
        pairSlope := ![(-3644420147813357/22958468750000000 : ℚ), (-565304237379/45859375000000 : ℚ), (36140275429591/15437500000000 : ℚ)]
        pairLower := ![(-1543/4840 : ℚ), (-235/1728 : ℚ), (1141/1388 : ℚ)]
        pairUpper := ![(-219/4496 : ℚ), (469/5184 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21437151491/5000000000000 : ℚ),(42874302983/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(311326664683/10000000000000 : ℚ),(77831666171/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(431202780031/10000000000000 : ℚ),(3368771719/78125000000 : ℚ)⟩, ⟨(41418211487/10000000000000 : ℚ),(1294319109/312500000000 : ℚ)⟩, ⟨(5833974013879/10000000000000 : ℚ),(145849350347/250000000000 : ℚ)⟩]
        upperPowers := ![⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-137774939563/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (3949077865887/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-792841205362657/54943600000000000 : ℚ), (-11275124463911/24770000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
        pairSlope := ![(-865475063521101/4292468750000000 : ℚ), (-4482653247153/48378906250000 : ℚ), (4583065980809/2031250000000 : ℚ)]
        pairLower := ![(-293/864 : ℚ), (-79/324 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-739/9680 : ℚ), (-17/3456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4052204103/10000000000000 : ℚ),(506525513/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7313107159/1000000000000 : ℚ),(73131071591/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(269727653717/5000000000000 : ℚ),(107891061487/2000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(732779/1250000000000 : ℚ),(5862233/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-49090653847/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (1392207877401/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-18893913364493331/1373590000000000000 : ℚ), (-2101873825029/4954000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
        pairSlope := ![(-1641983524531911/8584937500000000 : ℚ), (-16709031591597/193515625000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
        pairLower := ![(-293/864 : ℚ), (-79/324 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-739/9680 : ℚ), (-17/3456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3506475273/10000000000000 : ℚ),(1753237637/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12656435249/2000000000000 : ℚ),(31641088123/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(102212299729/2000000000000 : ℚ),(255530749323/5000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(898849/2000000000000 : ℚ),(2247123/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell111110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector cell11111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111110Data) reserveBounds (by decide +kernel)

private def cell111111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cell111111RightLower : Fin 4 → ℚ := Function.update cell11111RightLower 0 (7/8 : ℚ)

private def cell1111110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1246100484621/40000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (8705322973179/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(10970633238258801/5778830000000000000 : ℚ), (26676896413/79250000000000 : ℚ), (-25925937253299217/20900000000000000 : ℚ)]
        pairSlope := ![(-2610557748790057/72235375000000000 : ℚ), (1691816074929/24765625000000 : ℚ), (5798732382688011/2612500000000000 : ℚ)]
        pairLower := ![(-1613/9680 : ℚ), (-17/3456 : ℚ), (2339/2776 : ℚ)]
        pairUpper := ![(103/2248 : ℚ), (271/1296 : ℚ), (293/312 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91625035633/5000000000000 : ℚ),(183250071267/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(403024211721/5000000000000 : ℚ),(806048423443/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(79204403433/10000000000000 : ℚ),(39602201717/5000000000000 : ℚ)⟩, ⟨(732779/1250000000000 : ℚ),(5862233/10000000000000 : ℚ)⟩, ⟨(314861134827/500000000000 : ℚ),(6297222696541/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(151596961/625000000000 : ℚ),(2425551377/10000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(67517314219/80000000000 : ℚ),(65934877167/78125000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-2382354241397/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (16467131918787/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(9967593554713209/5778830000000000000 : ℚ), (6905342108943/22190000000000000 : ℚ), (-1507667996840709/1187500000000000 : ℚ)]
        pairSlope := ![(-1195771297251663/36117687500000000 : ℚ), (10951469010639/173359375000000 : ℚ), (1334643676738203/593750000000000 : ℚ)]
        pairLower := ![(-1613/9680 : ℚ), (-17/3456 : ℚ), (2339/2776 : ℚ)]
        pairUpper := ![(103/2248 : ℚ), (271/1296 : ℚ), (293/312 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85084080049/5000000000000 : ℚ),(170168160099/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187126499077/2500000000000 : ℚ),(748505996309/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(18104114447/2500000000000 : ℚ),(72416457789/10000000000000 : ℚ)⟩, ⟨(898849/2000000000000 : ℚ),(2247123/5000000000000 : ℚ)⟩, ⟨(1560880297703/2500000000000 : ℚ),(6243521190813/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1039519231/5000000000000 : ℚ),(2079038463/10000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(4206596215307/5000000000000 : ℚ),(1682638486123/2000000000000 : ℚ)⟩] }
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-6690236766937/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (45522074483199/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1259195461661729/2559990000000000000 : ℚ), (3038504162701/16040000000000000 : ℚ), (-41588669562529/27312500000000 : ℚ)]
          pairSlope := ![(-569504504845859/23999906250000000 : ℚ), (4810925341539/125312500000000 : ℚ), (68901169562529/27312500000000 : ℚ)]
          pairLower := ![(-147/1210 : ℚ), (-17/3456 : ℚ), (5115/5552 : ℚ)]
          pairUpper := ![(177/8992 : ℚ), (1553/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98385834807/5000000000000 : ℚ),(39354333923/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421500689659/5000000000000 : ℚ),(843001379319/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16873543999/5000000000000 : ℚ),(33747087999/10000000000000 : ℚ)⟩, ⟨(732779/1250000000000 : ℚ),(5862233/10000000000000 : ℚ)⟩, ⟨(8014375516929/10000000000000 : ℚ),(801437551693/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6195207/250000000000 : ℚ),(247808281/10000000000000 : ℚ)⟩, ⟨(59400002251/10000000000000 : ℚ),(14850000563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-2561517460597/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (17244780876631/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(376320261402121/853330000000000000 : ℚ), (1381017877329/8020000000000000 : ℚ), (-427262749848041/273125000000000 : ℚ)]
          pairSlope := ![(-85477510664491/3999984375000000 : ℚ), (2187656722647/62656250000000 : ℚ), (700387749848041/273125000000000 : ℚ)]
          pairLower := ![(-147/1210 : ℚ), (-17/3456 : ℚ), (5115/5552 : ℚ)]
          pairUpper := ![(177/8992 : ℚ), (1553/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91482766449/5000000000000 : ℚ),(182965532899/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78385367621/1000000000000 : ℚ),(783853676211/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7592816617/2500000000000 : ℚ),(30371266469/10000000000000 : ℚ)⟩, ⟨(898849/2000000000000 : ℚ),(2247123/5000000000000 : ℚ)⟩, ⟨(1995397874749/2500000000000 : ℚ),(7981591498997/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6363143/312500000000 : ℚ),(203620577/10000000000000 : ℚ)⟩, ⟨(54020709619/10000000000000 : ℚ),(2701035481/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-11480525407993/200000000000000 : ℚ)]
          slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (63956245336317/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(23465971379063/34360000000000000 : ℚ), (-10087152775301/1924375000000000 : ℚ), (-391663638984289/255312500000000 : ℚ)]
          pairSlope := ![(128734059422507/15462000000000000 : ℚ), (456993762867/4810937500000 : ℚ), (646976138984289/255312500000000 : ℚ)]
          pairLower := ![(-117/2420 : ℚ), (419/6912 : ℚ), (10287/11104 : ℚ)]
          pairUpper := ![(99/1124 : ℚ), (271/1296 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168831255999/5000000000000 : ℚ),(337662511999/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236874982727/2000000000000 : ℚ),(296093728409/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804144171/10000000000000 : ℚ),(701036043/2500000000000 : ℚ)⟩, ⟨(258236601/500000000000 : ℚ),(5164732021/10000000000000 : ℚ)⟩, ⟨(2033878862403/2500000000000 : ℚ),(8135515449613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-4439770948323/80000000000000 : ℚ)]
          slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (24471554801683/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(61856930956163/103080000000000000 : ℚ), (-6019625340373/1231600000000000 : ℚ), (-25151903487279/15957031250000 : ℚ)]
          pairSlope := ![(344520012561527/46386000000000000 : ℚ), (2117640002697/24054687500000 : ℚ), (41108934737279/15957031250000 : ℚ)]
          pairLower := ![(-117/2420 : ℚ), (419/6912 : ℚ), (10287/11104 : ℚ)]
          pairUpper := ![(99/1124 : ℚ), (271/1296 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(317126496307/10000000000000 : ℚ),(79281624077/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(278085850019/2500000000000 : ℚ),(1112343400077/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2410010103/10000000000000 : ℚ),(301251263/1250000000000 : ℚ)⟩, ⟨(4489296679/10000000000000 : ℚ),(112232417/250000000000 : ℚ)⟩, ⟨(8104487159087/10000000000000 : ℚ),(506530447443/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11111RightLower) (realVector cell111111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111110Data) reserveBounds (by decide +kernel)

private def cell1111111Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-1256511915057/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (15883194843603/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-236881409781927/71225500000000000 : ℚ), (36032642338147/33370000000000000 : ℚ), (-18458465088325873/15710000000000000 : ℚ)]
          pairSlope := ![(-332044253091441/4451593750000000 : ℚ), (-121132256031/13035156250000 : ℚ), (131720349364547/61367187500000 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-65/648 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-117/2420 : ℚ), (419/6912 : ℚ), (10287/11104 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18478116397/5000000000000 : ℚ),(7391246559/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73533309461/2500000000000 : ℚ),(58826647569/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52219986547/5000000000000 : ℚ),(20887994619/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2804144171/10000000000000 : ℚ),(701036043/2500000000000 : ℚ)⟩, ⟨(258236601/500000000000 : ℚ),(5164732021/10000000000000 : ℚ)⟩, ⟨(2033878862403/2500000000000 : ℚ),(8135515449613/10000000000000 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-466415430009/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (5833429641083/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-548259352701089/178063750000000000 : ℚ), (398511829351/417125000000000 : ℚ), (-1179588693991743/981875000000000 : ℚ)]
          pairSlope := ![(-305691967779363/4451593750000000 : ℚ), (-27225800109/3258789062500 : ℚ), (24987086808941/11506347656250 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-65/648 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-117/2420 : ℚ), (419/6912 : ℚ), (10287/11104 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2082211741/625000000000 : ℚ),(33315387857/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33144486597/1250000000000 : ℚ),(265155892777/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11997454499/1250000000000 : ℚ),(95979635993/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(2410010103/10000000000000 : ℚ),(301251263/1250000000000 : ℚ)⟩, ⟨(4489296679/10000000000000 : ℚ),(112232417/250000000000 : ℚ)⟩, ⟨(8104487159087/10000000000000 : ℚ),(506530447443/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-3550095066173/200000000000000 : ℚ)]
          slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (30545484881301/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(54254055186269/110518000000000000 : ℚ), (597228448117/802000000000000 : ℚ), (-35553816111596393/29470000000000000 : ℚ)]
          pairSlope := ![(-77432690150541/4317109375000000 : ℚ), (2971784450601/125312500000000 : ℚ), (9417450652627/4316894531250 : ℚ)]
          pairLower := ![(-371/3456 : ℚ), (-37/1296 : ℚ), (213/256 : ℚ)]
          pairUpper := ![(3/121 : ℚ), (109/864 : ℚ), (1293/1388 : ℚ)]
          anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203934689/19531250000 : ℚ),(104414560769/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(565657127431/10000000000000 : ℚ),(70707140929/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24163535281/10000000000000 : ℚ),(12081767641/5000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(231034529/5000000000000 : ℚ),(462069059/10000000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(412890093547/500000000000 : ℚ),(8257801870941/10000000000000 : ℚ)⟩] }
        { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-1343381897379/80000000000000 : ℚ)]
          slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (11436320942519/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(7541183772529/17268437500000000 : ℚ), (2678225823089/4010000000000000 : ℚ), (-18185234033052619/14735000000000000 : ℚ)]
          pairSlope := ![(-34676253536661/2158554687500000 : ℚ), (2683093099041/125312500000000 : ℚ), (254195338967069/115117187500000 : ℚ)]
          pairLower := ![(-371/3456 : ℚ), (-37/1296 : ℚ), (213/256 : ℚ)]
          pairUpper := ![(3/121 : ℚ), (109/864 : ℚ), (1293/1388 : ℚ)]
          anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95955849811/10000000000000 : ℚ),(23988962453/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(259916385057/5000000000000 : ℚ),(103966554023/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(864490997/400000000000 : ℚ),(10806137463/5000000000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(384081759/10000000000000 : ℚ),(2400511/62500000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(8228580299277/10000000000000 : ℚ),(4114290149639/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-471909573511/40000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (23618030614227/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-284356989077761/1221470000000000000 : ℚ), (36032642338147/33370000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
          pairSlope := ![(-254156769656757/6679914062500000 : ℚ), (-121132256031/13035156250000 : ℚ), (2244441457821/898437500000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-65/648 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(-119/19360 : ℚ), (419/6912 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69398466691/10000000000000 : ℚ),(17349616673/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4373709373/100000000000 : ℚ),(437370937301/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25937067523/5000000000000 : ℚ),(51874135047/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2674683/2500000000000 : ℚ),(10698733/10000000000000 : ℚ)⟩, ⟨(258236601/500000000000 : ℚ),(5164732021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-886141158221/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1755203982213/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-64534423508263/305367500000000000 : ℚ), (398511829351/417125000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
          pairSlope := ![(-461135950729641/13359828125000000 : ℚ), (-27225800109/3258789062500 : ℚ), (2280860701567/898437500000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-65/648 : ℚ), (233/256 : ℚ)]
          pairUpper := ![(-119/19360 : ℚ), (419/6912 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31647898507/5000000000000 : ℚ),(12659159403/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(398909995957/10000000000000 : ℚ),(199454997979/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5882272731/1250000000000 : ℚ),(47058181849/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8294007/10000000000000 : ℚ),(1036751/1250000000000 : ℚ)⟩, ⟨(4489296679/10000000000000 : ℚ),(112232417/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (15/16 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-6643860495311/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (45323135241471/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3758499866371/7077250000000000 : ℚ), (-602559130073/1141750000000000 : ℚ), (-38891789383591/25531250000000 : ℚ)]
            pairSlope := ![(2353674498197/2211640625000000 : ℚ), (3015022272957/89199218750000 : ℚ), (64423039383591/25531250000000 : ℚ)]
            pairLower := ![(-335/5728 : ℚ), (665/41472 : ℚ), (9599/10416 : ℚ)]
            pairUpper := ![(31/484 : ℚ), (109/864 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1563261293/80000000000 : ℚ),(97703830813/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(419658659643/5000000000000 : ℚ),(839317319287/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4688272579/10000000000000 : ℚ),(234413629/500000000000 : ℚ)⟩, ⟨(71227877/5000000000000 : ℚ),(28491151/2000000000000 : ℚ)⟩, ⟨(8020797561179/10000000000000 : ℚ),(401039878059/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-2543433537383/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (17167206683077/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(196147126579963/424635000000000000 : ℚ), (-2724767308159/5708750000000000 : ℚ), (-799118149277171/510625000000000 : ℚ)]
            pairSlope := ![(12509680918999/13269843750000000 : ℚ), (2719562314347/89199218750000 : ℚ), (1309743149277171/510625000000000 : ℚ)]
            pairLower := ![(-335/5728 : ℚ), (665/41472 : ℚ), (9599/10416 : ℚ)]
            pairUpper := ![(31/484 : ℚ), (109/864 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181673824097/10000000000000 : ℚ),(90836912049/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(780327576503/10000000000000 : ℚ),(97540947063/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4067850127/10000000000000 : ℚ),(254240633/625000000000 : ℚ)⟩, ⟨(28964987/2500000000000 : ℚ),(115859949/10000000000000 : ℚ)⟩, ⟨(3994052880739/5000000000000 : ℚ),(7988105761479/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-12806419085709/200000000000000 : ℚ), (-239591930504953/200000000000000 : ℚ), (-17/10 : ℚ), (-3852474533639/200000000000000 : ℚ)]
              slope := ![(-68512359690477/200000000000000 : ℚ), (433197377274987/200000000000000 : ℚ), (27/10 : ℚ), (32158719337347/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(257180942028057/830351562500000000 : ℚ), (2181915829473/5870000000000000 : ℚ), (-7107698979002811/4947812500000000 : ℚ)]
              pairSlope := ![(-600602341436559/103793945312500000 : ℚ), (976900247847/91718750000000 : ℚ), (751356547663743/309238281250000 : ℚ)]
              pairLower := ![(-1409/20736 : ℚ), (-37/1296 : ℚ), (469/512 : ℚ)]
              pairUpper := ![(43/1253 : ℚ), (439/5184 : ℚ), (2509/2604 : ℚ)]
              anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(3523410742719/5000000000000 : ℚ),(7046821485439/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113308074517/10000000000000 : ℚ),(56654037259/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(200554341331/250000000000 : ℚ),(8022173653241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29776591979/500000000000 : ℚ),(595531839581/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3514570249/5000000000000 : ℚ),(7029140499/10000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(222293587/2000000000000 : ℚ),(34733373/312500000000 : ℚ)⟩, ⟨(12736752917/10000000000000 : ℚ),(6368376459/5000000000000 : ℚ)⟩, ⟨(9045261769247/10000000000000 : ℚ),(282664430289/312500000000 : ℚ)⟩] }
            { offset := ![(-992511403959/16000000000000 : ℚ), (-98018119460587/80000000000000 : ℚ), (-7/4 : ℚ), (-292002577207/16000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (1402780716403/640000000000 : ℚ), (11/4 : ℚ), (2411712063717/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(285474266768413/1062850000000000000 : ℚ), (1914652535109/5870000000000000 : ℚ), (-233410384443401699/158330000000000000 : ℚ)]
              pairSlope := ![(-21134243731923/4151757812500000 : ℚ), (433008895149/45859375000000 : ℚ), (381453560984433/154619140625000 : ℚ)]
              pairLower := ![(-1409/20736 : ℚ), (-37/1296 : ℚ), (469/512 : ℚ)]
              pairUpper := ![(43/1253 : ℚ), (439/5184 : ℚ), (2509/2604 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(7001294247183/10000000000000 : ℚ),(437580890449/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20857326943/2000000000000 : ℚ),(26071658679/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(3985172489781/5000000000000 : ℚ),(7970344979563/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548116378117/10000000000000 : ℚ),(274058189059/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(49158827/80000000000 : ℚ),(48006667/78125000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2347539/25000000000 : ℚ),(939015601/10000000000000 : ℚ)⟩, ⟨(703604677/625000000000 : ℚ),(11257674833/10000000000000 : ℚ)⟩, ⟨(90284692641/100000000000 : ℚ),(9028469264101/10000000000000 : ℚ)⟩] }
          )
          (.split 2 (-19/64 : ℚ)
            (.cell
              { offset := ![(-15722746494511/200000000000000 : ℚ), (-303439064631911/200000000000000 : ℚ), (-17/10 : ℚ), (-3909867241621/200000000000000 : ℚ)]
                slope := ![(-77959557940977/200000000000000 : ℚ), (100534558743441/40000000000000 : ℚ), (27/10 : ℚ), (32459541030801/200000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(507766018429953/5717755000000000000 : ℚ), (10237761508367/65450000000000000 : ℚ), (-134759245917/83984375000 : ℚ)]
                pairSlope := ![(-5499393367167/1395936279296875 : ℚ), (99397155537/31958007812500 : ℚ), (218743620917/83984375000 : ℚ)]
                pairLower := ![(-667/13824 : ℚ), (-37/1296 : ℚ), (981/1024 : ℚ)]
                pairUpper := ![(1425/80192 : ℚ), (4177/82944 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(356987134861/400000000000 : ℚ),(4462339185763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5749804767/500000000000 : ℚ),(114996095341/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(9308755439207/10000000000000 : ℚ),(1163594429901/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(601102611681/10000000000000 : ℚ),(300551305841/5000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(2788872717/10000000000000 : ℚ),(1394436359/5000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(4453140947707/5000000000000 : ℚ),(1781256379083/2000000000000 : ℚ)⟩]
                upperPowers := ![⟨(37599001/2000000000000 : ℚ),(93997503/5000000000000 : ℚ)⟩, ⟨(97828337/312500000000 : ℚ),(626101357/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-6115841549969/80000000000000 : ℚ), (-24936508932039/16000000000000 : ℚ), (-7/4 : ℚ), (-296433887559/16000000000000 : ℚ)]
                slope := ![(-30003849833903/80000000000000 : ℚ), (204361625821551/80000000000000 : ℚ), (11/4 : ℚ), (12174693026441/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(433064368702977/5717755000000000000 : ℚ), (8748697327751/65450000000000000 : ℚ), (-173219859821/104980468750 : ℚ)]
                pairSlope := ![(-37940757436071/11167490234375000 : ℚ), (86260746771/31958007812500 : ℚ), (278200328571/104980468750 : ℚ)]
                pairLower := ![(-667/13824 : ℚ), (-37/1296 : ℚ), (981/1024 : ℚ)]
                pairUpper := ![(1425/80192 : ℚ), (4177/82944 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1781179209431/2000000000000 : ℚ),(2226474011789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21173849111/2000000000000 : ℚ),(26467311389/2500000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(928916481007/1000000000000 : ℚ),(9289164810071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110679027513/2000000000000 : ℚ),(276697568783/5000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(479328547/2000000000000 : ℚ),(149790171/625000000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(1777439737143/2000000000000 : ℚ),(2221799671429/2500000000000 : ℚ)⟩]
                upperPowers := ![⟨(153684653/10000000000000 : ℚ),(76842327/5000000000000 : ℚ)⟩, ⟨(673998039/2500000000000 : ℚ),(2695992157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-10256418154619/200000000000000 : ℚ), (-304692463961011/200000000000000 : ℚ), (-17/10 : ℚ), (-1140654839553/40000000000000 : ℚ)]
                slope := ![(-59573413684377/200000000000000 : ℚ), (503979135435729/200000000000000 : ℚ), (27/10 : ℚ), (41169714894693/200000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(793254363422019/11251115000000000000 : ℚ), (-119110184011/1002500000000000 : ℚ), (-130325561563/81054687500 : ℚ)]
                pairSlope := ![(121222661806323/21974833984375000 : ℚ), (515141424999/31328125000000 : ℚ), (211380249063/81054687500 : ℚ)]
                pairLower := ![(-323/27648 : ℚ), (19/2592 : ℚ), (1965/2048 : ℚ)]
                pairUpper := ![(267/5012 : ℚ), (439/5184 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(358461722307/400000000000 : ℚ),(2240385764419/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41935839689/2500000000000 : ℚ),(167743358757/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(9332946952513/10000000000000 : ℚ),(4666473476257/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(762402127679/10000000000000 : ℚ),(2382506649/31250000000 : ℚ)⟩]
                lowerPowers := ![⟨(15145889/2500000000000 : ℚ),(60583557/10000000000000 : ℚ)⟩, ⟨(17211559/10000000000000 : ℚ),(430289/250000000000 : ℚ)⟩, ⟨(2235774688671/2500000000000 : ℚ),(1788619750937/2000000000000 : ℚ)⟩]
                upperPowers := ![⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(12736752917/10000000000000 : ℚ),(6368376459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-3958108920707/80000000000000 : ℚ), (-125207121535059/80000000000000 : ℚ), (-7/4 : ℚ), (-2177190507643/80000000000000 : ℚ)]
                slope := ![(-22747009634041/80000000000000 : ℚ), (8196334412673/3200000000000 : ℚ), (11/4 : ℚ), (3109996053241/16000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(85193338229539/1406389375000000000 : ℚ), (-210941140229/2005000000000000 : ℚ), (-167527035179/101318359375 : ℚ)]
                pairSlope := ![(13102524436302/2746854248046875 : ℚ), (910781323389/62656250000000 : ℚ), (268845394554/101318359375 : ℚ)]
                pairLower := ![(-323/27648 : ℚ), (19/2592 : ℚ), (1965/2048 : ℚ)]
                pairUpper := ![(267/5012 : ℚ), (439/5184 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(8943365823931/10000000000000 : ℚ),(2235841455983/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155513607687/10000000000000 : ℚ),(19439200961/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(9314016378037/10000000000000 : ℚ),(4657008189019/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706817284827/10000000000000 : ℚ),(176704321207/2500000000000 : ℚ)⟩]
                lowerPowers := ![⟨(48498879/10000000000000 : ℚ),(151559/31250000000 : ℚ)⟩, ⟨(13460963/10000000000000 : ℚ),(3365241/2500000000000 : ℚ)⟩, ⟨(8924618421783/10000000000000 : ℚ),(1115577302723/1250000000000 : ℚ)⟩]
                upperPowers := ![⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(703604677/625000000000 : ℚ),(11257674833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
        )
      )
    )
  )
private theorem cell1111111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111111Data) reserveBounds (by decide +kernel)

private theorem cell111111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11111RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1111110Proof cell1111111Proof

private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell111110Proof cell111111Proof

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell11110Proof cell11111Proof

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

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
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesSecondPart000
end

section
namespace HlawkaHalfEta19FacesThirdPart004
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-28933337142997/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (114456230977113/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3202923953/97656250000 : ℚ), (-21181175520583429/113948750000000000 : ℚ), (-30525629169155593/99335000000000000 : ℚ)]
          pairSlope := ![(113883129381/390625000000 : ℚ), (1969717894340693/2848718750000000 : ℚ), (4839870456499/4966750000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (813/2248 : ℚ), (55/136 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (1013/1904 : ℚ), (2851/4160 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212745126051/2500000000000 : ℚ),(170196100841/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2119559832909/10000000000000 : ℚ),(211955983291/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩, ⟨(901323102029/2500000000000 : ℚ),(3605292408117/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-11382334458513/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (44550446194001/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11063049619129/350000000000000 : ℚ), (-33514043863230137/182318000000000000 : ℚ), (-60982985323907009/198670000000000000 : ℚ)]
          pairSlope := ![(763294542929/2734375000000 : ℚ), (19284148781209389/28487187500000000 : ℚ), (598560163121037/620843750000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (813/2248 : ℚ), (55/136 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (1013/1904 : ℚ), (2851/4160 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203255972473/2500000000000 : ℚ),(813023889893/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(405004056309/2000000000000 : ℚ),(1012510140773/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩, ⟨(3537819638469/10000000000000 : ℚ),(353781963847/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-44297025984171/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (149660033227011/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-288508867761403/3616250000000000 : ℚ), (-21181175520583429/113948750000000000 : ℚ), (-17655569934662523/31415000000000000 : ℚ)]
          pairSlope := ![(25784088794523/56503906250000 : ℚ), (1969717894340693/2848718750000000 : ℚ), (542442726313449/392687500000000 : ℚ)]
          pairLower := ![(2129/10368 : ℚ), (813/2248 : ℚ), (301/544 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (1013/1904 : ℚ), (4931/6240 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260570741083/2000000000000 : ℚ),(162856713177/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(692870524199/2500000000000 : ℚ),(2771482096797/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(139218777827/10000000000000 : ℚ),(34804694457/2500000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(252884681029/1250000000000 : ℚ),(2023077448233/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩, ⟨(1323933353481/2500000000000 : ℚ),(211829336557/400000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-17564381720519/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (58714306695759/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7044479482719/90406250000000 : ℚ), (-33514043863230137/182318000000000000 : ℚ), (-35637959906728973/62830000000000000 : ℚ)]
          pairSlope := ![(49960954632159/113007812500000 : ℚ), (19284148781209389/28487187500000000 : ℚ), (541947837825303/392687500000000 : ℚ)]
          pairLower := ![(2129/10368 : ℚ), (813/2248 : ℚ), (301/544 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (1013/1904 : ℚ), (4931/6240 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1254598694321/10000000000000 : ℚ),(627299347161/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1334416061267/5000000000000 : ℚ),(533766424507/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128623952373/10000000000000 : ℚ),(64311976187/5000000000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(1964087757933/10000000000000 : ℚ),(982043878967/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩, ⟨(5233757971057/10000000000000 : ℚ),(2616878985529/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-26935795342241/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (109415198195919/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-97432322142809/3248125000000000 : ℚ), (-23093700412111787/153132500000000000 : ℚ), (-28428827890536201/68930000000000000 : ℚ)]
          pairSlope := ![(54635316902739/203007812500000 : ℚ), (1456476586495713/2392695312500000 : ℚ), (124728766270797/107703125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (107/324 : ℚ), (727/1560 : ℚ)]
          pairUpper := ![(7789/20736 : ℚ), (2241/4496 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79222927477/1000000000000 : ℚ),(792229274771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1013103686999/5000000000000 : ℚ),(2026207373999/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(636321354497/5000000000000 : ℚ),(254528541799/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(14219133729/200000000000 : ℚ),(710956686451/10000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-10582475507951/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (42531913517247/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1498903626094279/51970000000000000 : ℚ), (-18201557746578851/122506000000000000 : ℚ), (-28542368533478319/68930000000000000 : ℚ)]
          pairSlope := ![(52175380246713/203007812500000 : ℚ), (227311994028087/382831250000000 : ℚ), (24801556814619/21540625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (107/324 : ℚ), (727/1560 : ℚ)]
          pairUpper := ![(7789/20736 : ℚ), (2241/4496 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(755891107709/10000000000000 : ℚ),(75589110771/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(966634398119/5000000000000 : ℚ),(1933268796239/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(306243580009/2500000000000 : ℚ),(1224974320037/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(676988013093/10000000000000 : ℚ),(338494006547/5000000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (7/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-38541070493641/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (27420427440981/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1620026839151201/25705000000000000 : ℚ), (-6662285265362177/41782700000000000 : ℚ), (-38433605350268673/59850400000000000 : ℚ)]
            pairSlope := ![(9792984567969/25102539062500 : ℚ), (1021809513091081/1632136718750000 : ℚ), (13935571209369251/9351625000000000 : ℚ)]
            pairLower := ![(1319/6912 : ℚ), (1669/4840 : ℚ), (1247/2080 : ℚ)]
            pairUpper := ![(4549/10368 : ℚ), (2241/4496 : ℚ), (8959/11104 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113356089687/1000000000000 : ℚ),(1133560896871/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2538928466757/10000000000000 : ℚ),(1269464233379/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(114217034061/10000000000000 : ℚ),(57108517031/5000000000000 : ℚ)⟩, ⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(2512282192443/10000000000000 : ℚ),(628070548111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1081425386453/10000000000000 : ℚ),(540712693227/5000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(700190539223/1250000000000 : ℚ),(1120304862757/2000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-15242724893337/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (53649152449453/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3149964695610279/51410000000000000 : ℚ), (-32846106257075201/208913500000000000 : ℚ), (-485958247390491321/748130000000000000 : ℚ)]
            pairSlope := ![(37772193087207/100410156250000 : ℚ), (6383485115974351/10445675000000000 : ℚ), (3488016449510619/2337906250000000 : ℚ)]
            pairLower := ![(1319/6912 : ℚ), (1669/4840 : ℚ), (1247/2080 : ℚ)]
            pairUpper := ![(4549/10368 : ℚ), (2241/4496 : ℚ), (8959/11104 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17011969747/156250000000 : ℚ),(1088766063809/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2438597838611/10000000000000 : ℚ),(609649459653/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52569389809/5000000000000 : ℚ),(105138779619/10000000000000 : ℚ)⟩, ⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(612207413819/2500000000000 : ℚ),(2448829655277/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(64861595157/625000000000 : ℚ),(1037785522513/10000000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(10823688091/19531250000 : ℚ),(5541728302593/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-34979967208259/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (128983471846623/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2627289109311203/49690000000000000 : ℚ), (-4009876909129169/27617500000000000 : ℚ), (-31146671315329073/43730000000000000 : ℚ)]
            pairSlope := ![(68364173628603/194101562500000 : ℚ), (102135498836481/172609375000000 : ℚ), (216707396518603/136656250000000 : ℚ)]
            pairLower := ![(457/2592 : ℚ), (107/324 : ℚ), (7009/11104 : ℚ)]
            pairUpper := ![(2875/6912 : ℚ), (427/880 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1028822564947/10000000000000 : ℚ),(257205641237/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1194291405987/5000000000000 : ℚ),(95543312479/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23062121531/2500000000000 : ℚ),(737987889/80000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(721799949317/2500000000000 : ℚ),(2887199797269/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(936250629687/10000000000000 : ℚ),(117031328711/1250000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-13809518162087/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (50381720302881/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2546534233757583/49690000000000000 : ℚ), (-3157828520467549/22094000000000000 : ℚ), (-7890906109608049/10932500000000000 : ℚ)]
            pairSlope := ![(32865458648913/97050781250000 : ℚ), (159258362749497/276175000000000 : ℚ), (1086750220768181/683281250000000 : ℚ)]
            pairLower := ![(457/2592 : ℚ), (107/324 : ℚ), (7009/11104 : ℚ)]
            pairUpper := ![(2875/6912 : ℚ), (427/880 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(986394154433/10000000000000 : ℚ),(493197077217/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458015639117/2000000000000 : ℚ),(1145039097793/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10572636987/1250000000000 : ℚ),(84581095897/10000000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(564307294973/2000000000000 : ℚ),(1410768237433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(448036951021/5000000000000 : ℚ),(896073902043/10000000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-54970081699329/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (171448921114641/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7168257575291/53750000000000 : ℚ), (-86236502137866689/260577500000000000 : ℚ), (-231329708407150007/485652500000000000 : ℚ)]
          pairSlope := ![(949352831753/1679687500000 : ℚ), (3949840320991761/4071523437500000 : ℚ), (3755760325815771/3035328125000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (2241/4496 : ℚ), (1013/1904 : ℚ)]
          pairUpper := ![(123/256 : ℚ), (2269/3808 : ℚ), (6059/8320 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(808383554401/5000000000000 : ℚ),(1616767108803/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3174980020641/10000000000000 : ℚ),(1587490010321/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩, ⟨(1061914618531/2500000000000 : ℚ),(33981267793/80000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-21883703629547/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (67531905019777/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5637388306241/43000000000000 : ℚ), (-344554860787790347/1042310000000000000 : ℚ), (-930876689384816781/1942610000000000000 : ℚ)]
          pairSlope := ![(462031567091/839843750000 : ℚ), (31233005907791821/32572187500000000 : ℚ), (1869917411975249/1517664062500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (2241/4496 : ℚ), (1013/1904 : ℚ)]
          pairUpper := ![(123/256 : ℚ), (2269/3808 : ℚ), (6059/8320 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1563121687823/10000000000000 : ℚ),(97695105489/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3069632046353/10000000000000 : ℚ),(1534816023177/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩, ⟨(1045209818463/2500000000000 : ℚ),(4180839273853/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-15698935409551/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (214559211551949/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5841641113349/25000000000000 : ℚ), (-448296568180957509/993290000000000000 : ℚ), (-64883537154532477/108477500000000000 : ℚ)]
          pairSlope := ![(618299450203/781250000000 : ℚ), (7307982359923931/6208062500000000 : ℚ), (480868272004939/338992187500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (5097/8992 : ℚ), (2269/3808 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (157/238 : ℚ), (401/520 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2308666971991/10000000000000 : ℚ),(288583371499/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3973318732443/10000000000000 : ℚ),(993329683111/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(4957706107667/10000000000000 : ℚ),(1239426526917/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-402633299/1024000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (85071968047319/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5799969884989/25000000000000 : ℚ), (-450345451374572941/993290000000000000 : ℚ), (-131074297086908683/216955000000000000 : ℚ)]
          pairSlope := ![(607653726683/781250000000 : ℚ), (283765161010121/242502441406250 : ℚ), (1922814152251083/1355968750000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (5097/8992 : ℚ), (2269/3808 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (157/238 : ℚ), (401/520 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89873504241/400000000000 : ℚ),(1123418803013/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1933453819257/5000000000000 : ℚ),(773381527703/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(4893705493981/10000000000000 : ℚ),(2446852746991/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-72945305853263/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (204879241719171/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1537312507163299/7426000000000000 : ℚ), (-86236502137866689/260577500000000000 : ℚ), (-1833851785617894227/2521760000000000000 : ℚ)]
          pairSlope := ![(53693280377541/72519531250000 : ℚ), (3949840320991761/4071523437500000 : ℚ), (12609012819281151/7880500000000000 : ℚ)]
          pairLower := ![(7789/20736 : ℚ), (2241/4496 : ℚ), (4943/7616 : ℚ)]
          pairUpper := ![(71/128 : ℚ), (2269/3808 : ℚ), (10219/12480 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2145450172153/10000000000000 : ℚ),(1072725086077/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(948515007959/2500000000000 : ℚ),(3794060031837/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14219133729/200000000000 : ℚ),(710956686451/10000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(3112518365857/10000000000000 : ℚ),(1556259182929/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩, ⟨(91084257687/156250000000 : ℚ),(5829392491969/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-29192223805413/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (81123670200749/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7616618358936627/37130000000000000 : ℚ), (-344554860787790347/1042310000000000000 : ℚ), (-1858908179595256769/2521760000000000000 : ℚ)]
          pairSlope := ![(105347575167021/145039062500000 : ℚ), (31233005907791821/32572187500000000 : ℚ), (12648849205178277/7880500000000000 : ℚ)]
          pairLower := ![(7789/20736 : ℚ), (2241/4496 : ℚ), (4943/7616 : ℚ)]
          pairUpper := ![(71/128 : ℚ), (2269/3808 : ℚ), (10219/12480 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1042579421621/5000000000000 : ℚ),(2085158843243/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3687439554579/10000000000000 : ℚ),(184371977729/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(676988013093/10000000000000 : ℚ),(338494006547/5000000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(121838655481/400000000000 : ℚ),(1522983193513/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩, ⟨(2885712045611/5000000000000 : ℚ),(5771424091223/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-97265028557387/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (49114086978933/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21725452028887087/68110000000000000 : ℚ), (-448296568180957509/993290000000000000 : ℚ), (-936215735561962569/1117907500000000000 : ℚ)]
          pairSlope := ![(127724509941183/133027343750000 : ℚ), (7307982359923931/6208062500000000 : ℚ), (12177886748248767/6986921875000000 : ℚ)]
          pairLower := ![(19109/41472 : ℚ), (5097/8992 : ℚ), (10615/15232 : ℚ)]
          pairUpper := ![(5/8 : ℚ), (157/238 : ℚ), (661/780 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2860736134039/10000000000000 : ℚ),(71518403351/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4547600646197/10000000000000 : ℚ),(2273800323099/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1234252590899/10000000000000 : ℚ),(12342525909/100000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(942931818293/2500000000000 : ℚ),(3771727273173/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(6395706318259/10000000000000 : ℚ),(319785315913/500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-1565310875689/3200000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (97755178810531/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3099079780167129/9730000000000000 : ℚ), (-450345451374572941/993290000000000000 : ℚ), (-761125000160827517/894326000000000000 : ℚ)]
          pairSlope := ![(1127099655522/1187744140625 : ℚ), (283765161010121/242502441406250 : ℚ), (489858166895643/279476875000000 : ℚ)]
          pairLower := ![(19109/41472 : ℚ), (5097/8992 : ℚ), (10615/15232 : ℚ)]
          pairUpper := ![(5/8 : ℚ), (157/238 : ℚ), (661/780 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27951979923/100000000000 : ℚ),(2795197992301/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(222170860933/500000000000 : ℚ),(4443417218661/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(593674234481/5000000000000 : ℚ),(1187348468963/10000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(3704234186329/10000000000000 : ℚ),(370423418633/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(1585746877351/2500000000000 : ℚ),(1268597501881/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-2380722228303/8000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (180248248356561/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-154865659960761/1051250000000000 : ℚ), (-15043243387615257/50451250000000000 : ℚ), (-3524691443239247561/5472085000000000000 : ℚ)]
          pairSlope := ![(100171814796927/164257812500000 : ℚ), (1143970324363537/1261281250000000 : ℚ), (25758794828343369/17100265625000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (427/880 : ℚ), (1811/3120 : ℚ)]
          pairUpper := ![(10685/20736 : ℚ), (5097/8992 : ℚ), (18503/22208 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1750531050221/10000000000000 : ℚ),(875265525111/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3337930525121/10000000000000 : ℚ),(1668965262561/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(2302302642677/10000000000000 : ℚ),(1151151321339/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6677190327/40000000000 : ℚ),(1669297581751/10000000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(6109114854063/10000000000000 : ℚ),(381819678379/625000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-23729166325477/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (71102455667243/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-610306458559839/4205000000000000 : ℚ), (-11997231222629479/40361000000000000 : ℚ), (-7132763062830412969/10944170000000000000 : ℚ)]
          pairSlope := ![(97742568965733/164257812500000 : ℚ), (451385472790857/504512500000000 : ℚ), (51602514530492289/34200531250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (427/880 : ℚ), (1811/3120 : ℚ)]
          pairUpper := ![(10685/20736 : ℚ), (5097/8992 : ℚ), (18503/22208 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847470225909/5000000000000 : ℚ),(1694940451819/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201995612691/625000000000 : ℚ),(3231929803057/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(1120264591037/5000000000000 : ℚ),(89621167283/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(807432536171/5000000000000 : ℚ),(1614865072343/10000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(6053616785007/10000000000000 : ℚ),(378351049063/625000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-76500535645989/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (211110868910331/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-811185567400703/3620000000000000 : ℚ), (-1811017762753645359/4341670000000000000 : ℚ), (-554136045623649983/820667500000000000 : ℚ)]
            pairSlope := ![(17372351065383/22625000000000 : ℚ), (15182471416657721/13567718750000000 : ℚ), (31273291989681807/20516687500000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (10753/19360 : ℚ), (3979/6240 : ℚ)]
            pairUpper := ![(1415/2592 : ℚ), (357/562 : ℚ), (2191/2776 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562503938573/2500000000000 : ℚ),(2250015754293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244341283461/625000000000 : ℚ),(3909460535377/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(741875881321/2500000000000 : ℚ),(593500705057/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(195086804543/1000000000000 : ℚ),(1950868045431/10000000000000 : ℚ)⟩, ⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩, ⟨(5278394827263/10000000000000 : ℚ),(10309364897/19531250000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-30641994546573/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (83664833390017/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-160937992406297/724000000000000 : ℚ), (-908295080417445967/2170835000000000000 : ℚ), (-2243636624708789951/3282670000000000000 : ℚ)]
            pairSlope := ![(85284745984089/113125000000000 : ℚ), (30138316421894791/27135437500000000 : ℚ), (15663215664994911/10258343750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (10753/19360 : ℚ), (3979/6240 : ℚ)]
            pairUpper := ![(1415/2592 : ℚ), (357/562 : ℚ), (2191/2776 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1094356948091/5000000000000 : ℚ),(2188713896183/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3802946972273/10000000000000 : ℚ),(1901473486137/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(725371886893/2500000000000 : ℚ),(2901487547573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(473177380831/2500000000000 : ℚ),(75708380933/400000000000 : ℚ)⟩, ⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩, ⟨(2608152749253/5000000000000 : ℚ),(5216305498507/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-90515674264807/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (234698818120263/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25835742582017/89900000000000 : ℚ), (-1811017762753645359/4341670000000000000 : ℚ), (-3430065447637493917/3789670000000000000 : ℚ)]
            pairSlope := ![(204416228259/228261718750 : ℚ), (15182471416657721/13567718750000000 : ℚ), (1351651301283543/740169921875000 : ℚ)]
            pairLower := ![(12467/27648 : ℚ), (10753/19360 : ℚ), (6059/8320 : ℚ)]
            pairUpper := ![(767/1296 : ℚ), (357/562 : ℚ), (1193/1388 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2662225713669/10000000000000 : ℚ),(266222571367/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2173137204817/5000000000000 : ℚ),(869254881927/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1164300930199/10000000000000 : ℚ),(5821504651/50000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(1061914618531/2500000000000 : ℚ),(33981267793/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(2426129499699/10000000000000 : ℚ),(24261294997/100000000000 : ℚ)⟩, ⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩, ⟨(1661183650357/2500000000000 : ℚ),(6644734601429/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-36368827171751/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (93303129373817/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2574525802459387/8990000000000000 : ℚ), (-908295080417445967/2170835000000000000 : ℚ), (-3490521869427282253/3789670000000000000 : ℚ)]
            pairSlope := ![(25200713189439/28532714843750 : ℚ), (30138316421894791/27135437500000000 : ℚ), (1361074142283791/740169921875000 : ℚ)]
            pairLower := ![(12467/27648 : ℚ), (10753/19360 : ℚ), (6059/8320 : ℚ)]
            pairUpper := ![(767/1296 : ℚ), (357/562 : ℚ), (1193/1388 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2597773369409/10000000000000 : ℚ),(259777336941/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4241051335173/10000000000000 : ℚ),(2120525667587/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(559422797517/5000000000000 : ℚ),(223769119007/2000000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(1045209818463/2500000000000 : ℚ),(4180839273853/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(236332525871/1000000000000 : ℚ),(2363325258711/10000000000000 : ℚ)⟩, ⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩, ⟨(65946262697/100000000000 : ℚ),(6594626269701/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-56916915382707/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (175247403218037/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-440893893963657/3163750000000000 : ℚ), (-179856505048096909/640265000000000000 : ℚ), (-15086111031548683/21134000000000000 : ℚ)]
          pairSlope := ![(1805501285541/3089599609375 : ℚ), (6993043530136587/8003312500000000 : ℚ), (16503008259017/10319335937500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (307/648 : ℚ), (3407/5552 : ℚ)]
          pairUpper := ![(6851/13824 : ℚ), (10753/19360 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1674026923019/10000000000000 : ℚ),(83701346151/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(649064456363/2000000000000 : ℚ),(405665285227/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(1337707709047/5000000000000 : ℚ),(535083083619/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1502535197911/10000000000000 : ℚ),(187816899739/1250000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-22673350641169/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (69072590282597/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-347071809870297/2531000000000000 : ℚ), (-71640530690616491/256106000000000000 : ℚ), (-76458052893881937/105670000000000000 : ℚ)]
          pairSlope := ![(14074337472561/24716796875000 : ℚ), (3445356450087981/4001656250000000 : ℚ), (1324640294111427/825546875000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (307/648 : ℚ), (3407/5552 : ℚ)]
          pairUpper := ![(6851/13824 : ℚ), (10753/19360 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404881261449/2500000000000 : ℚ),(1619525045797/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3139663194663/10000000000000 : ℚ),(392457899333/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(81590084143/312500000000 : ℚ),(2610882692577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(290142041307/2000000000000 : ℚ),(181338775817/1250000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-75189011037733/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (208824768971469/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-124480377832703/567500000000000 : ℚ), (-125240733647627451/314005000000000000 : ℚ), (-1007343329648463/1352500000000000 : ℚ)]
            pairSlope := ![(6705203550561/8867187500000 : ℚ), (427070832827463/392506250000000 : ℚ), (27375690725519/16906250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (7399/11104 : ℚ)]
            pairUpper := ![(929/1728 : ℚ), (757/1210 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(552860375277/2500000000000 : ℚ),(2211441501109/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3867125351323/10000000000000 : ℚ),(966781337831/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(3341739948057/10000000000000 : ℚ),(1670869974029/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1871864184687/10000000000000 : ℚ),(116991511543/625000000000 : ℚ)⟩, ⟨(2818631978057/10000000000000 : ℚ),(1409315989029/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-30107025576121/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (82732336726303/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-123428582550727/567500000000000 : ℚ), (-12552244258087921/31400500000000000 : ℚ), (-12257681861421043/16230000000000000 : ℚ)]
            pairSlope := ![(1316060622351/1773437500000 : ℚ), (8470699785546867/7850125000000000 : ℚ), (164822385893197/101437500000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (7399/11104 : ℚ)]
            pairUpper := ![(929/1728 : ℚ), (757/1210 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134406364179/625000000000 : ℚ),(430100365373/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1880280380143/5000000000000 : ℚ),(3760560760287/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(3274592999773/10000000000000 : ℚ),(1637296499887/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(362934229003/2000000000000 : ℚ),(226833893127/1250000000000 : ℚ)⟩, ⟨(2753302317091/10000000000000 : ℚ),(688325579273/2500000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-86184640940597/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (227564033692887/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-746592518222193/2782000000000000 : ℚ), (-125240733647627451/314005000000000000 : ℚ), (-53631935639156429/55630000000000000 : ℚ)]
            pairSlope := ![(18629289975303/21734375000000 : ℚ), (427070832827463/392506250000000 : ℚ), (165040929001313/86921875000000 : ℚ)]
            pairLower := ![(4573/10368 : ℚ), (707/1296 : ℚ), (33301/44416 : ℚ)]
            pairUpper := ![(497/864 : ℚ), (757/1210 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(633710595151/2500000000000 : ℚ),(506968476121/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421414877209/1000000000000 : ℚ),(4214148772091/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1096899338829/10000000000000 : ℚ),(109689933883/1000000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(4594921994681/10000000000000 : ℚ),(2297460997341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17553558673/78125000000 : ℚ),(449371102029/2000000000000 : ℚ)⟩, ⟨(2818631978057/10000000000000 : ℚ),(1409315989029/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-34597207800201/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (18076926605309/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3715103130483933/13910000000000000 : ℚ), (-12552244258087921/31400500000000000 : ℚ), (-27319966001740169/27815000000000000 : ℚ)]
            pairSlope := ![(45873169063173/54335937500000 : ℚ), (8470699785546867/7850125000000000 : ℚ), (33275995913969/17384375000000 : ℚ)]
            pairLower := ![(4573/10368 : ℚ), (707/1296 : ℚ), (33301/44416 : ℚ)]
            pairUpper := ![(497/864 : ℚ), (757/1210 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308903641073/1250000000000 : ℚ),(494245825717/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4108392410297/10000000000000 : ℚ),(2054196205149/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(526456012117/5000000000000 : ℚ),(210582404847/2000000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(2264613223399/5000000000000 : ℚ),(4529226446799/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21855828653/100000000000 : ℚ),(2185582865301/10000000000000 : ℚ)⟩, ⟨(2753302317091/10000000000000 : ℚ),(688325579273/2500000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (5/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-68285665748207/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (196538601180807/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-284756567488843/1656250000000000 : ℚ), (-741332541208429/3724825000000000 : ℚ), (-158481636899861997/175490000000000000 : ℚ)]
          pairSlope := ![(4440837522033/6469726562500 : ℚ), (16671854386117497/23280156250000000 : ℚ), (62872254808147/34275390625000 : ℚ)]
          pairLower := ![(3263/10368 : ℚ), (1583/4152 : ℚ), (191/272 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (1013/1904 : ℚ), (24621/27712 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2008401933769/10000000000000 : ℚ),(200840193377/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(363960372557/1000000000000 : ℚ),(3639603725571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(440950287607/10000000000000 : ℚ),(55118785951/1250000000000 : ℚ)⟩, ⟨(740122554423/10000000000000 : ℚ),(92515319303/1250000000000 : ℚ)⟩, ⟨(1924970396463/5000000000000 : ℚ),(3849940792927/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩, ⟨(3633223481863/5000000000000 : ℚ),(7266446963727/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-27294082066731/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (77726051896801/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4504204669228741/26500000000000000 : ℚ), (-29355268214318389/148993000000000000 : ℚ), (-4032347381408357/4387250000000000 : ℚ)]
          pairSlope := ![(139189257349767/207031250000000 : ℚ), (65347977081258291/93120625000000000 : ℚ), (253300816177769/137101562500000 : ℚ)]
          pairLower := ![(3263/10368 : ℚ), (1583/4152 : ℚ), (191/272 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (1013/1904 : ℚ), (24621/27712 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1949577290479/10000000000000 : ℚ),(24369716131/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706600471789/2000000000000 : ℚ),(1766501179473/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(416184339737/10000000000000 : ℚ),(208092169869/5000000000000 : ℚ)⟩, ⟨(705285276387/10000000000000 : ℚ),(176321319097/2500000000000 : ℚ)⟩, ⟨(3782485517319/10000000000000 : ℚ),(94562137933/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩, ⟨(7223605150219/10000000000000 : ℚ),(361180257511/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-59867313764469/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (36182699085753/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-22593513939263/162265625000000 : ℚ), (-157147459361556229/887832500000000000 : ℚ), (-9057662078342594387/9674630000000000000 : ℚ)]
          pairSlope := ![(24592703624109/40566406250000 : ℚ), (74009751657272481/110979062500000000 : ℚ), (11332871827735029/6046643750000000 : ℚ)]
          pairLower := ![(1481/5184 : ℚ), (813/2248 : ℚ), (4961/6928 : ℚ)]
          pairUpper := ![(7411/13824 : ℚ), (4267/8304 : ℚ), (11171/12480 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(440200836503/2500000000000 : ℚ),(1760803346013/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3350249915347/10000000000000 : ℚ),(837562478837/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(339549564103/10000000000000 : ℚ),(42443695513/1250000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(81175623923/200000000000 : ℚ),(4058781196151/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(232202211131/1250000000000 : ℚ),(1857617689049/10000000000000 : ℚ)⟩, ⟨(1656743656349/10000000000000 : ℚ),(33134873127/200000000000 : ℚ)⟩, ⟨(1482856602097/2000000000000 : ℚ),(3707141505243/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-4774199562697/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (71372608290643/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14242761665595031/103850000000000000 : ℚ), (-620965510430522561/3551330000000000000 : ℚ), (-288257953441479753/302332187500000000 : ℚ)]
          pairSlope := ![(120015551359737/202832031250000 : ℚ), (144748928408974107/221958125000000000 : ℚ), (57107604619153101/30233218750000000 : ℚ)]
          pairLower := ![(1481/5184 : ℚ), (813/2248 : ℚ), (4961/6928 : ℚ)]
          pairUpper := ![(7411/13824 : ℚ), (4267/8304 : ℚ), (11171/12480 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170507127239/1000000000000 : ℚ),(1705071272391/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(811052366939/2500000000000 : ℚ),(3244209467757/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9966615459/312500000000 : ℚ),(318931694689/10000000000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(3991569606587/10000000000000 : ℚ),(997892401647/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(360121033653/2000000000000 : ℚ),(900302584133/5000000000000 : ℚ)⟩, ⟨(1602496469829/10000000000000 : ℚ),(160249646983/1000000000000 : ℚ)⟩, ⟨(737331915471/1000000000000 : ℚ),(7373319154711/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-95854810167781/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (9732904259391/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1251287294628993/4262500000000000 : ℚ), (-741332541208429/3724825000000000 : ℚ), (-17342751698053/12656250000000 : ℚ)]
          pairSlope := ![(31169451021867/33300781250000 : ℚ), (16671854386117497/23280156250000000 : ℚ), (29999001698053/12656250000000 : ℚ)]
          pairLower := ![(2831/6912 : ℚ), (1583/4152 : ℚ), (463/544 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (1013/1904 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140962956129/500000000000 : ℚ),(2819259122581/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2252987097081/5000000000000 : ℚ),(4505974194163/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(179612920021/2000000000000 : ℚ),(449032300053/5000000000000 : ℚ)⟩, ⟨(740122554423/10000000000000 : ℚ),(92515319303/1250000000000 : ℚ)⟩, ⟨(6470705682581/10000000000000 : ℚ),(3235352841291/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-38554967803559/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (96834183667441/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4993757611093071/17050000000000000 : ℚ), (-29355268214318389/148993000000000000 : ℚ), (-11856225696239/8437500000000 : ℚ)]
          pairSlope := ![(61592814698157/66601562500000 : ℚ), (65347977081258291/93120625000000000 : ℚ), (20293725696239/8437500000000 : ℚ)]
          pairLower := ![(2831/6912 : ℚ), (1583/4152 : ℚ), (463/544 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (1013/1904 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2753926271681/10000000000000 : ℚ),(1376963135841/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(880310760613/2000000000000 : ℚ),(2200776901533/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(858863971129/10000000000000 : ℚ),(85886397113/1000000000000 : ℚ)⟩, ⟨(705285276387/10000000000000 : ℚ),(176321319097/2500000000000 : ℚ)⟩, ⟨(3209377144449/5000000000000 : ℚ),(6418754288899/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-81404292896167/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (219532985678907/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5821404019135253/25360000000000000 : ℚ), (-157147459361556229/887832500000000000 : ℚ), (-26606605937901/19208984375000 : ℚ)]
          pairSlope := ![(32027342777307/39625000000000 : ℚ), (74009751657272481/110979062500000000 : ℚ), (45815590312901/19208984375000 : ℚ)]
          pairLower := ![(1265/3456 : ℚ), (813/2248 : ℚ), (11889/13856 : ℚ)]
          pairUpper := ![(6331/10368 : ℚ), (4267/8304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2394243908709/10000000000000 : ℚ),(239424390871/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50817820759/125000000000 : ℚ),(4065425660721/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(662972230251/10000000000000 : ℚ),(165743057563/2500000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(1322818064659/2000000000000 : ℚ),(206690322603/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(1656743656349/10000000000000 : ℚ),(33134873127/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-32643712570879/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (87102741281413/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1445760514450039/6340000000000000 : ℚ), (-620965510430522561/3551330000000000000 : ℚ), (-873251530646377/614687500000000 : ℚ)]
          pairSlope := ![(39389792188077/49531250000000 : ℚ), (144748928408974107/221958125000000000 : ℚ), (1487939030646377/614687500000000 : ℚ)]
          pairLower := ![(1265/3456 : ℚ), (813/2248 : ℚ), (11889/13856 : ℚ)]
          pairUpper := ![(6331/10368 : ℚ), (4267/8304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2331693755061/10000000000000 : ℚ),(1165846877531/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3959215512791/10000000000000 : ℚ),(494901939099/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(630479800663/10000000000000 : ℚ),(78809975083/1250000000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(656365119943/1000000000000 : ℚ),(6563651199431/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(1602496469829/10000000000000 : ℚ),(160249646983/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-98702125719991/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (247848723353043/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2797602886291237/8675000000000000 : ℚ), (-279203423909098231/810325000000000000 : ℚ), (-58833249132209023/56741937500000000 : ℚ)]
            pairSlope := ![(65560267389069/67773437500000 : ℚ), (25144406925444471/25322656250000000 : ℚ), (141088772766883809/70927421875000000 : ℚ)]
            pairLower := ![(9571/20736 : ℚ), (4267/8304 : ℚ), (2917/3808 : ℚ)]
            pairUpper := ![(161/256 : ℚ), (2269/3808 : ℚ), (50085/55424 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(580600739529/2000000000000 : ℚ),(1451501848823/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147447793301/2500000000000 : ℚ),(917958234641/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(620008010821/5000000000000 : ℚ),(1240016021643/10000000000000 : ℚ)⟩, ⟨(1656743656349/10000000000000 : ℚ),(33134873127/200000000000 : ℚ)⟩, ⟨(4869076762707/10000000000000 : ℚ),(1217269190677/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩, ⟨(3803614523637/5000000000000 : ℚ),(304289161891/400000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-39721748544713/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (98688907287333/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5588213328355917/17350000000000000 : ℚ), (-279079248066869227/810325000000000000 : ℚ), (-9603362189347653447/9078710000000000000 : ℚ)]
            pairSlope := ![(64810672210647/67773437500000 : ℚ), (24869522961224907/25322656250000000 : ℚ), (142430117288116217/70927421875000000 : ℚ)]
            pairLower := ![(9571/20736 : ℚ), (4267/8304 : ℚ), (2917/3808 : ℚ)]
            pairUpper := ![(161/256 : ℚ), (2269/3808 : ℚ), (50085/55424 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(354658469149/1250000000000 : ℚ),(2837267753193/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4485859422151/10000000000000 : ℚ),(560732427769/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47719831823/400000000000 : ℚ),(149124474447/1250000000000 : ℚ)⟩, ⟨(1602496469829/10000000000000 : ℚ),(160249646983/1000000000000 : ℚ)⟩, ⟨(2402307516893/5000000000000 : ℚ),(4804615033787/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩, ⟨(7568799195257/10000000000000 : ℚ),(3784399597629/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-24606560234069/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (56946720065319/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-636481781300333/1437500000000000 : ℚ), (-146302024751583851/314326000000000000 : ℚ), (-223349521861548201/199437500000000000 : ℚ)]
            pairSlope := ![(72448233230313/61767578125000 : ℚ), (58866562269357969/49113437500000000 : ℚ), (12993399149153969/6232421875000000 : ℚ)]
            pairLower := ![(22187/41472 : ℚ), (9635/16608 : ℚ), (6077/7616 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (157/238 : ℚ), (3183/3464 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1809305899563/5000000000000 : ℚ),(3618611799127/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1318211112623/2500000000000 : ℚ),(5272844450493/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1847258737729/10000000000000 : ℚ),(184725873773/1000000000000 : ℚ)⟩, ⟨(2299020446009/10000000000000 : ℚ),(229902044601/1000000000000 : ℚ)⟩, ⟨(5436234878317/10000000000000 : ℚ),(2718117439159/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(7957902964787/10000000000000 : ℚ),(1989475741197/2500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-9943170306109/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (113839372284891/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-511447737294473/1150000000000000 : ℚ), (-735245477290721567/1571630000000000000 : ℚ), (-4563486783031899413/3988750000000000000 : ℚ)]
            pairSlope := ![(3600932361723/3088378906250 : ℚ), (58545057104919441/49113437500000000 : ℚ), (131347020036072911/62324218750000000 : ℚ)]
            pairLower := ![(22187/41472 : ℚ), (9635/16608 : ℚ), (6077/7616 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (157/238 : ℚ), (3183/3464 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177556612609/500000000000 : ℚ),(3551132252181/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(129362923051/250000000000 : ℚ),(5174516922041/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89518936489/500000000000 : ℚ),(1790378729781/10000000000000 : ℚ)⟩, ⟨(447455188589/2000000000000 : ℚ),(1118637971473/5000000000000 : ℚ)⟩, ⟨(5375221035599/10000000000000 : ℚ),(13438052589/25000000000 : ℚ)⟩]
            upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(990539024049/1250000000000 : ℚ),(7924312192393/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-25268191212543/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (289530351348129/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1322101520819451/2886250000000000 : ℚ), (-279203423909098231/810325000000000000 : ℚ), (-200322183693353/139218750000000 : ℚ)]
            pairSlope := ![(54160489554093/45097656250000 : ℚ), (25144406925444471/25322656250000000 : ℚ), (339540933693353/139218750000000 : ℚ)]
            pairLower := ![(7411/13824 : ℚ), (4267/8304 : ℚ), (6725/7616 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (2269/3808 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3715910472431/10000000000000 : ℚ),(232244404527/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5361673173113/10000000000000 : ℚ),(2680836586557/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(232202211131/1250000000000 : ℚ),(1857617689049/10000000000000 : ℚ)⟩, ⟨(1656743656349/10000000000000 : ℚ),(33134873127/200000000000 : ℚ)⟩, ⟨(223334838841/312500000000 : ℚ),(7146714842913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-10215544466349/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (23162810772893/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10631134055441493/23090000000000000 : ℚ), (-279079248066869227/810325000000000000 : ℚ), (-205596440338381/139218750000000 : ℚ)]
            pairSlope := ![(53878794697359/45097656250000 : ℚ), (24869522961224907/25322656250000000 : ℚ), (344815190338381/139218750000000 : ℚ)]
            pairLower := ![(7411/13824 : ℚ), (4267/8304 : ℚ), (6725/7616 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (2269/3808 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182420436899/500000000000 : ℚ),(3648408737981/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5264275175657/10000000000000 : ℚ),(2632137587829/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(360121033653/2000000000000 : ℚ),(900302584133/5000000000000 : ℚ)⟩, ⟨(1602496469829/10000000000000 : ℚ),(160249646983/1000000000000 : ℚ)⟩, ⟨(14204786717/20000000000 : ℚ),(7102393358501/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-149686757201321/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (322151036338989/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6038484753340461/10412500000000000 : ℚ), (-146302024751583851/314326000000000000 : ℚ), (-4921689427807/3339843750000 : ℚ)]
            pairSlope := ![(28195873889769/20336914062500 : ℚ), (58866562269357969/49113437500000000 : ℚ), (8261533177807/3339843750000 : ℚ)]
            pairLower := ![(16571/27648 : ℚ), (9635/16608 : ℚ), (13693/15232 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (157/238 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(440255168239/1000000000000 : ℚ),(4402551682391/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5965759932203/10000000000000 : ℚ),(1491439983051/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2510437944901/10000000000000 : ℚ),(1255218972451/5000000000000 : ℚ)⟩, ⟨(2299020446009/10000000000000 : ℚ),(229902044601/1000000000000 : ℚ)⟩, ⟨(7500712652091/10000000000000 : ℚ),(1875178163023/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-60706393560033/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (129267809119273/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24381043370771379/41650000000000000 : ℚ), (-735245477290721567/1571630000000000000 : ℚ), (-36384362058619/24046875000000 : ℚ)]
            pairSlope := ![(14082816531177/10168457031250 : ℚ), (58545057104919441/49113437500000000 : ℚ), (60431237058619/24046875000000 : ℚ)]
            pairLower := ![(16571/27648 : ℚ), (9635/16608 : ℚ), (13693/15232 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (157/238 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1084042742143/2500000000000 : ℚ),(4336170968573/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5875809505421/10000000000000 : ℚ),(2937904752711/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(611749677519/2500000000000 : ℚ),(2446998710077/10000000000000 : ℚ)⟩, ⟨(447455188589/2000000000000 : ℚ),(1118637971473/5000000000000 : ℚ)⟩, ⟨(3730436196247/5000000000000 : ℚ),(1492174478499/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-89894576332613/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (233683538674653/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18799478727042941/66605000000000000 : ℚ), (-15203350040208641/47659625000000000 : ℚ), (-953775112970280291/894979375000000000 : ℚ)]
            pairSlope := ![(14468752154286/16260986328125 : ℚ), (11273270490082137/11914906250000000 : ℚ), (9051733165341711/4474896875000000 : ℚ)]
            pairLower := ![(4549/10368 : ℚ), (2241/4496 : ℚ), (10765/13856 : ℚ)]
            pairUpper := ![(16571/27648 : ℚ), (9635/16608 : ℚ), (22699/24960 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(660989531857/2500000000000 : ℚ),(2643958127429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4327472938419/10000000000000 : ℚ),(216373646921/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1081425386453/10000000000000 : ℚ),(540712693227/5000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(5058428673731/10000000000000 : ℚ),(1264607168433/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2510437944901/10000000000000 : ℚ),(1255218972451/5000000000000 : ℚ)⟩, ⟨(2299020446009/10000000000000 : ℚ),(229902044601/1000000000000 : ℚ)⟩, ⟨(483657365281/625000000000 : ℚ),(7738517844497/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-36114667370429/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (92887666365813/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1070278439326669/3806000000000000 : ℚ), (-1214000845709023193/3812770000000000000 : ℚ), (-3894044094315720357/3579917500000000000 : ℚ)]
            pairSlope := ![(4076652435453/4645996093750 : ℚ), (111342478890147159/119149062500000000 : ℚ), (9142206411091611/4474896875000000 : ℚ)]
            pairLower := ![(4549/10368 : ℚ), (2241/4496 : ℚ), (10765/13856 : ℚ)]
            pairUpper := ![(16571/27648 : ℚ), (9635/16608 : ℚ), (22699/24960 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1289809548943/5000000000000 : ℚ),(2579619097887/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4222166652991/10000000000000 : ℚ),(65971353953/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(64861595157/625000000000 : ℚ),(1037785522513/10000000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(998997575563/2000000000000 : ℚ),(624373484727/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(611749677519/2500000000000 : ℚ),(2446998710077/10000000000000 : ℚ)⟩, ⟨(447455188589/2000000000000 : ℚ),(1118637971473/5000000000000 : ℚ)⟩, ⟨(192546622177/250000000000 : ℚ),(7701864887081/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-114341173022209/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (271897362552429/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2446914058110157/6110000000000000 : ℚ), (-1630587432986732457/3714730000000000000 : ℚ), (-225162991982872969/196527812500000000 : ℚ)]
            pairSlope := ![(65703145841217/59667968750000 : ℚ), (134118889243739787/116085312500000000 : ℚ), (10387131068126553/4913195312500000 : ℚ)]
            pairLower := ![(10685/20736 : ℚ), (5097/8992 : ℚ), (22373/27712 : ℚ)]
            pairUpper := ![(1145/1728 : ℚ), (671/1038 : ℚ), (1441/1560 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1681487838561/5000000000000 : ℚ),(3362975677123/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5035136343563/10000000000000 : ℚ),(1258784085891/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6677190327/40000000000 : ℚ),(1669297581751/10000000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(5611153521667/10000000000000 : ℚ),(1402788380417/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(411449684883/1250000000000 : ℚ),(658319495813/2000000000000 : ℚ)⟩, ⟨(1539529284363/5000000000000 : ℚ),(3079058568727/10000000000000 : ℚ)⟩, ⟨(8071538686143/10000000000000 : ℚ),(126117791971/156250000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-46141040785809/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (108559926456927/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2453225126154053/6110000000000000 : ℚ), (-327428630666457781/742946000000000000 : ℚ), (-736389460214621783/628889000000000000 : ℚ)]
            pairSlope := ![(65192447944269/59667968750000 : ℚ), (6662135003285439/5804265625000000 : ℚ), (8403469746136647/3930556250000000 : ℚ)]
            pairLower := ![(10685/20736 : ℚ), (5097/8992 : ℚ), (22373/27712 : ℚ)]
            pairUpper := ![(1145/1728 : ℚ), (671/1038 : ℚ), (1441/1560 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(823947156889/2500000000000 : ℚ),(3295788627557/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2467271055839/5000000000000 : ℚ),(4934542111679/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(807432536171/5000000000000 : ℚ),(1614865072343/10000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(1387857822151/2500000000000 : ℚ),(1110286257721/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40306939313/125000000000 : ℚ),(3224555145041/10000000000000 : ℚ)⟩, ⟨(1506309491427/5000000000000 : ℚ),(602523796571/2000000000000 : ℚ)⟩, ⟨(8039578901009/10000000000000 : ℚ),(803957890101/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-4482145576343/8000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (268459600263867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32536493536379/83900000000000 : ℚ), (-15203350040208641/47659625000000000 : ℚ), (-700659714706209/482968750000000 : ℚ)]
            pairSlope := ![(17737837937631/16386718750000 : ℚ), (11273270490082137/11914906250000000 : ℚ), (1183628464706209/482968750000000 : ℚ)]
            pairLower := ![(3469/6912 : ℚ), (2241/4496 : ℚ), (24621/27712 : ℚ)]
            pairUpper := ![(13763/20736 : ℚ), (9635/16608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3295695276721/10000000000000 : ℚ),(1647847638361/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62143425987/125000000000 : ℚ),(4971474078961/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(62184411889/400000000000 : ℚ),(777305148613/5000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(3633223481863/5000000000000 : ℚ),(7266446963727/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3306495525633/10000000000000 : ℚ),(1653247762817/5000000000000 : ℚ)⟩, ⟨(2299020446009/10000000000000 : ℚ),(229902044601/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-1808040565269/3200000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (107147231400539/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13041498750083333/33560000000000000 : ℚ), (-1214000845709023193/3812770000000000000 : ℚ), (-35960510997737/24148437500000 : ℚ)]
            pairSlope := ![(140736216609027/131093750000000 : ℚ), (111342478890147159/119149062500000000 : ℚ), (60108948497737/24148437500000 : ℚ)]
            pairLower := ![(3469/6912 : ℚ), (2241/4496 : ℚ), (24621/27712 : ℚ)]
            pairUpper := ![(13763/20736 : ℚ), (9635/16608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64572877331/200000000000 : ℚ),(3228643866551/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608791087503/1250000000000 : ℚ),(194813148001/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(300387297851/2000000000000 : ℚ),(187742061157/1250000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(7223605150219/10000000000000 : ℚ),(361180257511/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1619710322461/5000000000000 : ℚ),(3239420644923/10000000000000 : ℚ)⟩, ⟨(447455188589/2000000000000 : ℚ),(1118637971473/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-136014795055249/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (303297398492157/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6936205262071/13609375000000 : ℚ), (-1630587432986732457/3714730000000000000 : ℚ), (-24758417901197/16684375000000 : ℚ)]
            pairSlope := ![(21754744599177/17011718750000 : ℚ), (134118889243739787/116085312500000000 : ℚ), (41442792901197/16684375000000 : ℚ)]
            pairLower := ![(7877/13824 : ℚ), (5097/8992 : ℚ), (50085/55424 : ℚ)]
            pairUpper := ![(929/1296 : ℚ), (671/1038 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2000217574341/5000000000000 : ℚ),(4000435148683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1123323698119/2000000000000 : ℚ),(1404154622649/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(136881022981/625000000000 : ℚ),(2190096367697/10000000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(3803614523637/5000000000000 : ℚ),(304289161891/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(814027204883/2000000000000 : ℚ),(127191750763/312500000000 : ℚ)⟩, ⟨(1539529284363/5000000000000 : ℚ),(3079058568727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-55063889567831/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (121486836055783/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2407067094634023/4690000000000000 : ℚ), (-327428630666457781/742946000000000000 : ℚ), (-317800286726643/208554687500000 : ℚ)]
            pairSlope := ![(11673851417559/9160156250000 : ℚ), (6662135003285439/5804265625000000 : ℚ), (526354974226643/208554687500000 : ℚ)]
            pairLower := ![(7877/13824 : ℚ), (5097/8992 : ℚ), (50085/55424 : ℚ)]
            pairUpper := ![(929/1296 : ℚ), (671/1038 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3933134969129/10000000000000 : ℚ),(393313496913/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2761064455813/5000000000000 : ℚ),(5522128911627/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2129362399193/10000000000000 : ℚ),(1064681199597/5000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(7568799195257/10000000000000 : ℚ),(3784399597629/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40029434909/100000000000 : ℚ),(4002943490901/10000000000000 : ℚ)⟩, ⟨(1506309491427/5000000000000 : ℚ),(602523796571/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-52134155278589/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (165825276661557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-312653076242869/2825000000000000 : ℚ), (-6662285265362177/41782700000000000 : ℚ), (-7216104970368330563/7379290000000000000 : ℚ)]
          pairSlope := ![(2925832098681/5517578125000 : ℚ), (1021809513091081/1632136718750000 : ℚ), (44364374127682713/23060281250000000 : ℚ)]
          pairLower := ![(887/3456 : ℚ), (1669/4840 : ℚ), (2287/3120 : ℚ)]
          pairUpper := ![(3469/6912 : ℚ), (2241/4496 : ℚ), (20063/22208 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47917422131/312500000000 : ℚ),(1533357508193/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(614167691339/2000000000000 : ℚ),(383854807087/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(254240475589/10000000000000 : ℚ),(25424047559/1000000000000 : ℚ)⟩, ⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(540394914807/1250000000000 : ℚ),(4323159318457/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(62184411889/400000000000 : ℚ),(777305148613/5000000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(7601395786917/10000000000000 : ℚ),(3800697893459/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-20734367053397/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (65252773287031/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-306742613516343/2825000000000000 : ℚ), (-32846106257075201/208913500000000000 : ℚ), (-7354497361807863847/7379290000000000000 : ℚ)]
          pairSlope := ![(5689844663229/11035156250000 : ℚ), (6383485115974351/10445675000000000 : ℚ), (22372396878373659/11530140625000000 : ℚ)]
          pairLower := ![(887/3456 : ℚ), (1669/4840 : ℚ), (2287/3120 : ℚ)]
          pairUpper := ![(3469/6912 : ℚ), (2241/4496 : ℚ), (20063/22208 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(740513109049/5000000000000 : ℚ),(1481026218099/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(296603514941/1000000000000 : ℚ),(2966035149411/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(237526564093/10000000000000 : ℚ),(118763282047/5000000000000 : ℚ)⟩, ⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(21282704909/50000000000 : ℚ),(4256540981801/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(300387297851/2000000000000 : ℚ),(187742061157/1250000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(3781443983723/5000000000000 : ℚ),(7562887967447/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-59788130852111/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (180762798554109/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1134365990489497/7598000000000000 : ℚ), (-150384087324340909/1158947500000000000 : ℚ), (-36528980242133/26031250000000 : ℚ)]
            pairSlope := ![(22593686425191/37099609375000 : ℚ), (3911103075418187/7243421875000000 : ℚ), (62560230242133/26031250000000 : ℚ)]
            pairLower := ![(743/2304 : ℚ), (1669/4840 : ℚ), (5407/6240 : ℚ)]
            pairUpper := ![(5243/10368 : ℚ), (3867/8992 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70338977473/400000000000 : ℚ),(879237218413/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3347459232483/10000000000000 : ℚ),(836864808121/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(29433854091/625000000000 : ℚ),(470941665457/10000000000000 : ℚ)⟩, ⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(1358356612901/2000000000000 : ℚ),(3395891532253/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15866792667/100000000000 : ℚ),(1586679266701/10000000000000 : ℚ)⟩, ⟨(204893534867/2000000000000 : ℚ),(32014614823/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-23838840787199/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (71311408680611/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-279394346351007/1899500000000000 : ℚ), (-295291597413838517/2317895000000000000 : ℚ), (-74948852413777/52062500000000 : ℚ)]
            pairSlope := ![(11020712184963/18549804687500 : ℚ), (15200064829767829/28973687500000000 : ℚ), (127011352413777/52062500000000 : ℚ)]
            pairLower := ![(743/2304 : ℚ), (1669/4840 : ℚ), (5407/6240 : ℚ)]
            pairUpper := ![(5243/10368 : ℚ), (3867/8992 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1702774341941/10000000000000 : ℚ),(851387170971/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32414276673/100000000000 : ℚ),(3241427667301/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(445033221731/10000000000000 : ℚ),(111258305433/2500000000000 : ℚ)⟩, ⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(842912332007/1250000000000 : ℚ),(6743298656057/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(306699724543/2000000000000 : ℚ),(383374655679/2500000000000 : ℚ)⟩, ⟨(491070852569/5000000000000 : ℚ),(982141705139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-77771469351117/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (213312406236993/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7991026122141603/35237500000000000 : ℚ), (-92177516865218719/453775000000000000 : ℚ), (-66664873210063/46484375000000 : ℚ)]
            pairSlope := ![(13424666000976/17205810546875 : ℚ), (20241124872679029/28360937500000000 : ℚ), (113149248210063/46484375000000 : ℚ)]
            pairLower := ![(3641/9216 : ℚ), (1607/3872 : ℚ), (4397/4992 : ℚ)]
            pairUpper := ![(2929/5184 : ℚ), (2241/4496 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(285924519673/1250000000000 : ℚ),(457479231477/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3950229745129/10000000000000 : ℚ),(395022974513/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(814762767563/10000000000000 : ℚ),(203690691891/2500000000000 : ℚ)⟩, ⟨(18614330543/200000000000 : ℚ),(930716527151/10000000000000 : ℚ)⟩, ⟨(3549368612691/5000000000000 : ℚ),(7098737225383/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-31160568647681/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (84563117902021/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7930617799143521/35237500000000000 : ℚ), (-36498166062181379/181510000000000000 : ℚ), (-34208062317389/23242187500000 : ℚ)]
            pairSlope := ![(52756030141533/68823242187500 : ℚ), (3965433497384777/5672187500000000 : ℚ), (57450249817389/23242187500000 : ℚ)]
            pairLower := ![(3641/9216 : ℚ), (1607/3872 : ℚ), (4397/4992 : ℚ)]
            pairUpper := ![(2929/5184 : ℚ), (2241/4496 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556438725851/2500000000000 : ℚ),(445150980681/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(768755617291/2000000000000 : ℚ),(480472260807/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(777794889609/10000000000000 : ℚ),(77779488961/1000000000000 : ℚ)⟩, ⟨(890679491179/10000000000000 : ℚ),(44533974559/500000000000 : ℚ)⟩, ⟨(7053833342697/10000000000000 : ℚ),(3526916671349/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-7477185837597/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (26900062609941/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9357830979113367/138890000000000000 : ℚ), (-7757959818432323/66477500000000000 : ℚ), (-6671968554021049/6582500000000000 : ℚ)]
            pairSlope := ![(51103169327187/135634765625000 : ℚ), (4200026892415299/8309687500000000 : ℚ), (40379604992657/20570312500000 : ℚ)]
            pairLower := ![(295/1296 : ℚ), (107/324 : ℚ), (4187/5552 : ℚ)]
            pairUpper := ![(3641/9216 : ℚ), (1607/3872 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(549793076293/5000000000000 : ℚ),(1099586152587/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2490746537957/10000000000000 : ℚ),(1245373268979/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22982430317/1250000000000 : ℚ),(183859442537/10000000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(4667931338507/10000000000000 : ℚ),(1166982834627/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(814762767563/10000000000000 : ℚ),(203690691891/2500000000000 : ℚ)⟩, ⟨(18614330543/200000000000 : ℚ),(930716527151/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-14777544778819/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (52601387806297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-284051254299233/4340312500000000 : ℚ), (-1216304169936509/10636400000000000 : ℚ), (-68039963947248727/65825000000000000 : ℚ)]
            pairSlope := ![(24585539719077/67817382812500 : ℚ), (814572641493963/1661937500000000 : ℚ), (1018708057457979/514257812500000 : ℚ)]
            pairLower := ![(295/1296 : ℚ), (107/324 : ℚ), (4187/5552 : ℚ)]
            pairUpper := ![(3641/9216 : ℚ), (1607/3872 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1055538912771/10000000000000 : ℚ),(263884728193/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2390972173013/10000000000000 : ℚ),(1195486086507/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6829781047/400000000000 : ℚ),(5335766443/312500000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(36820282941/80000000000 : ℚ),(2301267683813/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(777794889609/10000000000000 : ℚ),(77779488961/1000000000000 : ℚ)⟩, ⟨(890679491179/10000000000000 : ℚ),(44533974559/500000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-53661810716143/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (168868312535709/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8300001825778449/65230000000000000 : ℚ), (-347896143785599/1853750000000000 : ℚ), (-6405977915735223/5933000000000000 : ℚ)]
            pairSlope := ![(34831731529953/63701171875000 : ℚ), (31479344531019/46343750000000 : ℚ), (945373174430599/463515625000000 : ℚ)]
            pairLower := ![(1609/5184 : ℚ), (521/1296 : ℚ), (17333/22208 : ℚ)]
            pairUpper := ![(2155/4608 : ℚ), (427/880 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1578288550473/10000000000000 : ℚ),(789144275237/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3127190972883/10000000000000 : ℚ),(781797743221/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4247230571/100000000000 : ℚ),(424723057101/10000000000000 : ℚ)⟩, ⟨(170788389967/2000000000000 : ℚ),(213485487459/2500000000000 : ℚ)⟩, ⟨(5121339636123/10000000000000 : ℚ),(1280334909031/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(642382905463/5000000000000 : ℚ),(1284765810927/10000000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-21353351140293/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (66485767218541/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2037854959421623/16307500000000000 : ℚ), (-11004073363082903/59320000000000000 : ℚ), (-65401224830528239/59330000000000000 : ℚ)]
            pairSlope := ![(33868943481267/63701171875000 : ℚ), (492654940491879/741500000000000 : ℚ), (955055047850181/463515625000000 : ℚ)]
            pairLower := ![(1609/5184 : ℚ), (521/1296 : ℚ), (17333/22208 : ℚ)]
            pairUpper := ![(2155/4608 : ℚ), (427/880 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(762619683581/5000000000000 : ℚ),(1525239367163/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604416065623/2000000000000 : ℚ),(755520082029/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(400590264891/10000000000000 : ℚ),(100147566223/2500000000000 : ℚ)⟩, ⟨(81590573323/1000000000000 : ℚ),(815905733231/10000000000000 : ℚ)⟩, ⟨(2529133749681/5000000000000 : ℚ),(5058267499363/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(247372094861/2000000000000 : ℚ),(618430237153/5000000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-1942429988993/8000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (158575054055481/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-64290509012071/604500000000000 : ℚ), (-7757959818432323/66477500000000000 : ℚ), (-17379959874107/12187500000000 : ℚ)]
            pairSlope := ![(3899349465543/7871093750000 : ℚ), (4200026892415299/8309687500000000 : ℚ), (29567459874107/12187500000000 : ℚ)]
            pairLower := ![(241/864 : ℚ), (107/324 : ℚ), (9739/11104 : ℚ)]
            pairUpper := ![(3137/6912 : ℚ), (1607/3872 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(714128672423/5000000000000 : ℚ),(1428257344847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2936575075101/10000000000000 : ℚ),(1468287537551/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(318316323587/10000000000000 : ℚ),(79579080897/2500000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(1754422841791/2500000000000 : ℚ),(1403538273433/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1184838427041/10000000000000 : ℚ),(592419213521/5000000000000 : ℚ)⟩, ⟨(18614330543/200000000000 : ℚ),(930716527151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-19287803357183/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (2492711678171/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24213307022483/232500000000000 : ℚ), (-1216304169936509/10636400000000000 : ℚ), (-8322891044553/5687500000000 : ℚ)]
            pairSlope := ![(581759715627/1210937500000 : ℚ), (814572641493963/1661937500000000 : ℚ), (14010391044553/5687500000000 : ℚ)]
            pairLower := ![(241/864 : ℚ), (107/324 : ℚ), (9739/11104 : ℚ)]
            pairUpper := ![(3137/6912 : ℚ), (1607/3872 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1377700239797/10000000000000 : ℚ),(688850119899/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(708156726753/2500000000000 : ℚ),(2832626907013/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(298630440763/10000000000000 : ℚ),(74657610191/2500000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(3485908748787/5000000000000 : ℚ),(278872699903/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(569475015001/5000000000000 : ℚ),(1138950030003/10000000000000 : ℚ)⟩, ⟨(890679491179/10000000000000 : ℚ),(44533974559/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-65872830742431/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (192137005466037/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-496852588686353/2820000000000000 : ℚ), (-347896143785599/1853750000000000 : ℚ), (-277001252085437/190429687500000 : ℚ)]
            pairSlope := ![(4902487672437/7343750000000 : ℚ), (31479344531019/46343750000000 : ℚ), (467430939585437/190429687500000 : ℚ)]
            pairLower := ![(1231/3456 : ℚ), (521/1296 : ℚ), (39541/44416 : ℚ)]
            pairUpper := ![(1795/3456 : ℚ), (427/880 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(387487239661/2000000000000 : ℚ),(968718099153/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711618538763/2000000000000 : ℚ),(444761586727/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(153988280791/2500000000000 : ℚ),(123190624633/2000000000000 : ℚ)⟩, ⟨(170788389967/2000000000000 : ℚ),(213485487459/2500000000000 : ℚ)⟩, ⟨(7305873547057/10000000000000 : ℚ),(3652936773529/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-26312126773069/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (75934728824317/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-32722446969283/188000000000000 : ℚ), (-11004073363082903/59320000000000000 : ℚ), (-568696721325331/380859375000000 : ℚ)]
            pairSlope := ![(4794620904351/7343750000000 : ℚ), (492654940491879/741500000000000 : ℚ), (949556096325331/380859375000000 : ℚ)]
            pairLower := ![(1231/3456 : ℚ), (521/1296 : ℚ), (39541/44416 : ℚ)]
            pairUpper := ![(1795/3456 : ℚ), (427/880 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(939718813323/5000000000000 : ℚ),(1879437626647/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3451578582923/10000000000000 : ℚ),(862894645731/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(584967688101/10000000000000 : ℚ),(292483844051/5000000000000 : ℚ)⟩, ⟨(81590573323/1000000000000 : ℚ),(815905733231/10000000000000 : ℚ)⟩, ⟨(3631763549963/5000000000000 : ℚ),(7263527099927/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (7/8 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-81598969294821/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (219863399929209/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2609103952102687/10635000000000000 : ℚ), (-15043243387615257/50451250000000000 : ℚ), (-12058116058976133807/10944170000000000000 : ℚ)]
          pairSlope := ![(11284611642081/13847656250000 : ℚ), (1143970324363537/1261281250000000 : ℚ), (35302190866513077/17100265625000000 : ℚ)]
          pairLower := ![(2875/6912 : ℚ), (427/880 : ℚ), (4931/6240 : ℚ)]
          pairUpper := ![(7877/13824 : ℚ), (5097/8992 : ℚ), (40711/44416 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119998484257/500000000000 : ℚ),(2399969685141/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4071544443133/10000000000000 : ℚ),(2035772221567/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(936250629687/10000000000000 : ℚ),(117031328711/1250000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(1323933353481/2500000000000 : ℚ),(211829336557/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(136881022981/625000000000 : ℚ),(2190096367697/10000000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(7904333936093/10000000000000 : ℚ),(3952166968047/5000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-32723226658371/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (87237696456779/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1728486556324263/7090000000000000 : ℚ), (-11997231222629479/40361000000000000 : ℚ), (-1231502407994360937/1094417000000000000 : ℚ)]
          pairSlope := ![(11099596474359/13847656250000 : ℚ), (451385472790857/504512500000000 : ℚ), (35676058269967791/17100265625000000 : ℚ)]
          pairLower := ![(2875/6912 : ℚ), (427/880 : ℚ), (4931/6240 : ℚ)]
          pairUpper := ![(7877/13824 : ℚ), (5097/8992 : ℚ), (40711/44416 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2337373332739/10000000000000 : ℚ),(116868666637/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123917182467/312500000000 : ℚ),(793069967789/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(448036951021/5000000000000 : ℚ),(896073902043/10000000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(5233757971057/10000000000000 : ℚ),(2616878985529/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2129362399193/10000000000000 : ℚ),(1064681199597/5000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(1967496210971/2500000000000 : ℚ),(1573996968777/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-98828703075931/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (248048800859799/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21097222603805301/64970000000000000 : ℚ), (-15043243387615257/50451250000000000 : ℚ), (-29968356295523/20453125000000 : ℚ)]
          pairSlope := ![(30742356693339/31723632812500 : ℚ), (1143970324363537/1261281250000000 : ℚ), (50421481295523/20453125000000 : ℚ)]
          pairLower := ![(2155/4608 : ℚ), (427/880 : ℚ), (11171/12480 : ℚ)]
          pairUpper := ![(6473/10368 : ℚ), (5097/8992 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581345312211/2000000000000 : ℚ),(90835205033/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2296748156109/5000000000000 : ℚ),(4593496312219/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(642382905463/5000000000000 : ℚ),(1284765810927/10000000000000 : ℚ)⟩, ⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(1482856602097/2000000000000 : ℚ),(3707141505243/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩, ⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-7954726473223/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (98770918682953/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-21072086438153783/64970000000000000 : ℚ), (-11997231222629479/40361000000000000 : ℚ), (-61534302966271/40906250000000 : ℚ)]
          pairSlope := ![(121564603460547/126894531250000 : ℚ), (451385472790857/504512500000000 : ℚ), (102440552966271/40906250000000 : ℚ)]
          pairLower := ![(2155/4608 : ℚ), (427/880 : ℚ), (11171/12480 : ℚ)]
          pairUpper := ![(6473/10368 : ℚ), (5097/8992 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(568194748087/2000000000000 : ℚ),(710243435109/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4489587212861/10000000000000 : ℚ),(2244793606431/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(247372094861/2000000000000 : ℚ),(618430237153/5000000000000 : ℚ)⟩, ⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(737331915471/1000000000000 : ℚ),(7373319154711/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩, ⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-106046624595259/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (51861187137573/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2363382742796919/6550000000000000 : ℚ), (-1811017762753645359/4341670000000000000 : ℚ), (-1414565289844442743/1200917500000000000 : ℚ)]
          pairSlope := ![(13192770256983/12792968750000 : ℚ), (15182471416657721/13567718750000000 : ℚ), (6456245205208539/3002293750000000 : ℚ)]
          pairLower := ![(6851/13824 : ℚ), (10753/19360 : ℚ), (10219/12480 : ℚ)]
          pairUpper := ![(551/864 : ℚ), (357/562 : ℚ), (2581/2776 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3119018370447/10000000000000 : ℚ),(194938648153/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4801961771997/10000000000000 : ℚ),(2400980885999/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1502535197911/10000000000000 : ℚ),(187816899739/1250000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(91084257687/156250000000 : ℚ),(5829392491969/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1484199279899/5000000000000 : ℚ),(2968398559799/10000000000000 : ℚ)⟩, ⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩, ⟨(8214763512883/10000000000000 : ℚ),(2053690878221/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-42734234622363/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (103388287276527/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7094736521639729/19650000000000000 : ℚ), (-908295080417445967/2170835000000000000 : ℚ), (-723221834702298141/600458750000000000 : ℚ)]
          pairSlope := ![(13065018055371/12792968750000 : ℚ), (30138316421894791/27135437500000000 : ℚ), (32661598767768789/15011468750000000 : ℚ)]
          pairLower := ![(6851/13824 : ℚ), (10753/19360 : ℚ), (10219/12480 : ℚ)]
          pairUpper := ![(551/864 : ℚ), (357/562 : ℚ), (2581/2776 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3052445330167/10000000000000 : ℚ),(381555666271/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2349733801739/5000000000000 : ℚ),(4699467603479/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(290142041307/2000000000000 : ℚ),(181338775817/1250000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(2885712045611/5000000000000 : ℚ),(5771424091223/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1451189439677/5000000000000 : ℚ),(580475775871/2000000000000 : ℚ)⟩, ⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩, ⟨(1636980432931/2000000000000 : ℚ),(511556385291/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-24631384983223/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (284914432927899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6615616135875661/14866250000000000 : ℚ), (-1811017762753645359/4341670000000000000 : ℚ), (-52869679064617/35328125000000 : ℚ)]
          pairSlope := ![(136443260512809/116142578125000 : ℚ), (15182471416657721/13567718750000000 : ℚ), (88197804064617/35328125000000 : ℚ)]
          pairLower := ![(4979/9216 : ℚ), (10753/19360 : ℚ), (22699/24960 : ℚ)]
          pairUpper := ![(443/648 : ℚ), (357/562 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3622262497531/10000000000000 : ℚ),(905565624383/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82440518787/156250000000 : ℚ),(5276193202369/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(948394631343/5000000000000 : ℚ),(1896789262687/10000000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(483657365281/625000000000 : ℚ),(7738517844497/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(28650191683/80000000000 : ℚ),(447659245047/1250000000000 : ℚ)⟩, ⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-49766937522271/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (113913798114611/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-53162770653940209/118930000000000000 : ℚ), (-908295080417445967/2170835000000000000 : ℚ), (-3194067317873/2078125000000 : ℚ)]
          pairSlope := ![(135636975492273/116142578125000 : ℚ), (30138316421894791/27135437500000000 : ℚ), (5272192317873/2078125000000 : ℚ)]
          pairLower := ![(4979/9216 : ℚ), (10753/19360 : ℚ), (22699/24960 : ℚ)]
          pairUpper := ![(443/648 : ℚ), (357/562 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3554781251589/10000000000000 : ℚ),(355478125159/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51778999143/100000000000 : ℚ),(5177899914301/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1839285154577/10000000000000 : ℚ),(919642577289/5000000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(192546622177/250000000000 : ℚ),(7701864887081/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(351381571621/1000000000000 : ℚ),(3513815716211/10000000000000 : ℚ)⟩, ⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-73802613104533/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (41278408033239/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25822480549790797/122030000000000000 : ℚ), (-179856505048096909/640265000000000000 : ℚ), (-24267025081797749/21134000000000000 : ℚ)]
          pairSlope := ![(44257983460659/59584960937500 : ℚ), (6993043530136587/8003312500000000 : ℚ), (174803750957043/82554687500000 : ℚ)]
          pairLower := ![(1019/2592 : ℚ), (307/648 : ℚ), (8959/11104 : ℚ)]
          pairUpper := ![(4979/9216 : ℚ), (10753/19360 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(542666272827/2500000000000 : ℚ),(2170665091309/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(955518704473/2500000000000 : ℚ),(3822074817893/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(100499943451/1250000000000 : ℚ),(803999547609/10000000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(700190539223/1250000000000 : ℚ),(1120304862757/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(948394631343/5000000000000 : ℚ),(1896789262687/10000000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-29541703811463/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (81740360154519/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12795269657205219/61015000000000000 : ℚ), (-71640530690616491/256106000000000000 : ℚ), (-124012901287228641/105670000000000000 : ℚ)]
          pairSlope := ![(21707070922953/29792480468750 : ℚ), (3445356450087981/4001656250000000 : ℚ), (883924035306297/412773437500000 : ℚ)]
          pairLower := ![(1019/2592 : ℚ), (307/648 : ℚ), (8959/11104 : ℚ)]
          pairUpper := ![(4979/9216 : ℚ), (10753/19360 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2110121700817/10000000000000 : ℚ),(1055060850409/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1857735458057/5000000000000 : ℚ),(743094183223/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(30693241397/400000000000 : ℚ),(383665517463/5000000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(10823688091/19531250000 : ℚ),(5541728302593/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1839285154577/10000000000000 : ℚ),(919642577289/5000000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-86632109141863/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (45661446260991/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-234276629339331/872500000000000 : ℚ), (-179856505048096909/640265000000000000 : ℚ), (-7532718362719/5078125000000 : ℚ)]
          pairSlope := ![(11736615401991/13632812500000 : ℚ), (6993043530136587/8003312500000000 : ℚ), (12610843362719/5078125000000 : ℚ)]
          pairLower := ![(749/1728 : ℚ), (307/648 : ℚ), (20063/22208 : ℚ)]
          pairUpper := ![(4043/6912 : ℚ), (10753/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2548003210053/10000000000000 : ℚ),(1274001605027/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264244480677/625000000000 : ℚ),(4227911690833/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(209296907051/2000000000000 : ℚ),(130810566907/1250000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(7601395786917/10000000000000 : ℚ),(3800697893459/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-34780170737393/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (3627540608571/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1399102217348579/5235000000000000 : ℚ), (-71640530690616491/256106000000000000 : ℚ), (-46411056845081/30468750000000 : ℚ)]
          pairSlope := ![(11562475932441/13632812500000 : ℚ), (3445356450087981/4001656250000000 : ℚ), (76879806845081/30468750000000 : ℚ)]
          pairLower := ![(749/1728 : ℚ), (307/648 : ℚ), (20063/22208 : ℚ)]
          pairUpper := ![(4043/6912 : ℚ), (10753/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(621074477453/2500000000000 : ℚ),(2484297909813/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030551309253/2500000000000 : ℚ),(4122205237013/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1003644060417/10000000000000 : ℚ),(501822030209/5000000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(3781443983723/5000000000000 : ℚ),(7562887967447/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (15/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-20016336121607/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (50004851501457/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-35061086423345843/105430000000000000 : ℚ), (-147440088260402409/365402200000000000 : ℚ), (-3511204486625438773/2897366000000000000 : ℚ)]
            pairSlope := ![(50328717476751/51479492187500 : ℚ), (62546350770638427/57094093750000000 : ℚ), (495214238974125573/226356718750000000 : ℚ)]
            pairLower := ![(40289/82944 : ℚ), (22065/40096 : ℚ), (18503/22208 : ℚ)]
            pairUpper := ![(353/576 : ℚ), (757/1210 : ℚ), (4861/5208 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2943578841411/10000000000000 : ℚ),(735894710353/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4630078842727/10000000000000 : ℚ),(578759855341/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(355814868841/2500000000000 : ℚ),(284651895073/2000000000000 : ℚ)⟩, ⟨(1993552983899/10000000000000 : ℚ),(19935529839/100000000000 : ℚ)⟩, ⟨(6109114854063/10000000000000 : ℚ),(381819678379/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1332971928753/5000000000000 : ℚ),(2665943857507/10000000000000 : ℚ)⟩, ⟨(2818631978057/10000000000000 : ℚ),(1409315989029/5000000000000 : ℚ)⟩, ⟨(2075331851643/2500000000000 : ℚ),(8301327406573/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-40287291649413/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (99580758865797/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-547326625715237/1647343750000000 : ℚ), (-1847518837368834457/4567527500000000000 : ℚ), (-2245097391862281331/1810853750000000000 : ℚ)]
            pairSlope := ![(99522963886743/102958984375000 : ℚ), (24816166863680269/22837637500000000 : ℚ), (62662143627853161/28294589843750000 : ℚ)]
            pairLower := ![(40289/82944 : ℚ), (22065/40096 : ℚ), (18503/22208 : ℚ)]
            pairUpper := ![(353/576 : ℚ), (757/1210 : ℚ), (4861/5208 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1438831844621/5000000000000 : ℚ),(2877663689243/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4526398130263/10000000000000 : ℚ),(565799766283/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(171598770749/1250000000000 : ℚ),(1372790165993/10000000000000 : ℚ)⟩, ⟨(967448668263/5000000000000 : ℚ),(1934897336527/10000000000000 : ℚ)⟩, ⟨(6053616785007/10000000000000 : ℚ),(378351049063/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(520293746499/2000000000000 : ℚ),(162591795781/625000000000 : ℚ)⟩, ⟨(2753302317091/10000000000000 : ℚ),(688325579273/2500000000000 : ℚ)⟩, ⟨(8272757141111/10000000000000 : ℚ),(1034094642639/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-114035330667187/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (271439220169683/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13839394089839651/34555000000000000 : ℚ), (-147440088260402409/365402200000000000 : ℚ), (-218871499587691/144726562500000 : ℚ)]
            pairSlope := ![(37021422961287/33745117187500 : ℚ), (62546350770638427/57094093750000000 : ℚ), (363598062087691/144726562500000 : ℚ)]
            pairLower := ![(29057/55296 : ℚ), (22065/40096 : ℚ), (40711/44416 : ℚ)]
            pairUpper := ![(281/432 : ℚ), (757/1210 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3353980313739/10000000000000 : ℚ),(167699015687/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1256663056341/2500000000000 : ℚ),(1005330445073/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27499454551/156250000000 : ℚ),(351993018253/2000000000000 : ℚ)⟩, ⟨(1993552983899/10000000000000 : ℚ),(19935529839/100000000000 : ℚ)⟩, ⟨(7904333936093/10000000000000 : ℚ),(3952166968047/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(626225780929/2000000000000 : ℚ),(1565564452323/5000000000000 : ℚ)⟩, ⟨(2818631978057/10000000000000 : ℚ),(1409315989029/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-46015339263751/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (108371629467827/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13873705976209467/34555000000000000 : ℚ), (-1847518837368834457/4567527500000000000 : ℚ), (-89932426834381/57890625000000 : ℚ)]
            pairSlope := ![(9181841188671/8436279296875 : ℚ), (24816166863680269/22837637500000000 : ℚ), (147823051834381/57890625000000 : ℚ)]
            pairLower := ![(29057/55296 : ℚ), (22065/40096 : ℚ), (40711/44416 : ℚ)]
            pairUpper := ![(281/432 : ℚ), (757/1210 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3286809947409/10000000000000 : ℚ),(328680994741/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1231495789407/2500000000000 : ℚ),(4925983157629/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1704244521409/10000000000000 : ℚ),(170424452141/1000000000000 : ℚ)⟩, ⟨(967448668263/5000000000000 : ℚ),(1934897336527/10000000000000 : ℚ)⟩, ⟨(1967496210971/2500000000000 : ℚ),(1573996968777/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3064517290101/10000000000000 : ℚ),(1532258645051/5000000000000 : ℚ)⟩, ⟨(2753302317091/10000000000000 : ℚ),(688325579273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-96225129586147/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (243914059049301/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-126940442930453/403437500000000 : ℚ), (-60776616986956913/153831250000000000 : ℚ), (-49303030739444889/39890000000000000 : ℚ)]
            pairSlope := ![(11903432022981/12607421875000 : ℚ), (41579160424916121/38457812500000000 : ℚ), (138023268154443/62328125000000 : ℚ)]
            pairLower := ![(2467/5184 : ℚ), (707/1296 : ℚ), (35071/41664 : ℚ)]
            pairUpper := ![(2075/3456 : ℚ), (1557/2506 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2830150870179/10000000000000 : ℚ),(141507543509/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4516927019431/10000000000000 : ℚ),(564615877429/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(269334023267/2000000000000 : ℚ),(84166882271/625000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(785082718021/1250000000000 : ℚ),(6280661744169/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2522317723543/10000000000000 : ℚ),(315289715443/1250000000000 : ℚ)⟩, ⟨(2766498085191/10000000000000 : ℚ),(345812260649/1250000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-7741336479861/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (97076493364191/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2027103891063461/6455000000000000 : ℚ), (-243607953806340099/615325000000000000 : ℚ), (-50457753225047857/39890000000000000 : ℚ)]
            pairSlope := ![(94057718544909/100859375000000 : ℚ), (82453852772766909/76915625000000000 : ℚ), (174709834109517/77910156250000 : ℚ)]
            pairLower := ![(2467/5184 : ℚ), (707/1296 : ℚ), (35071/41664 : ℚ)]
            pairUpper := ![(2075/3456 : ℚ), (1557/2506 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69119075713/250000000000 : ℚ),(2764763028521/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441256788019/1000000000000 : ℚ),(4412567880191/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1297586835243/10000000000000 : ℚ),(324396708811/2500000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(622679780569/1000000000000 : ℚ),(6226797805691/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(307349154629/1250000000000 : ℚ),(2458793237033/10000000000000 : ℚ)⟩, ⟨(2701442644337/10000000000000 : ℚ),(1350721322169/5000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-108197857311511/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (262605591224991/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1188250983496561/3192500000000000 : ℚ), (-60776616986956913/153831250000000000 : ℚ), (-195960156644927/128769531250000 : ℚ)]
            pairSlope := ![(10454140354041/9976562500000 : ℚ), (41579160424916121/38457812500000000 : ℚ), (324729687894927/128769531250000 : ℚ)]
            pairLower := ![(1765/3456 : ℚ), (707/1296 : ℚ), (76735/83328 : ℚ)]
            pairUpper := ![(1643/2592 : ℚ), (1557/2506 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127291596837/400000000000 : ℚ),(1591144960463/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2431533252083/5000000000000 : ℚ),(4863066504167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1629527278377/10000000000000 : ℚ),(814763639189/5000000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(8004733100491/10000000000000 : ℚ),(2001183275123/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2920161889987/10000000000000 : ℚ),(730040472497/2500000000000 : ℚ)⟩, ⟨(2766498085191/10000000000000 : ℚ),(345812260649/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-43617347940597/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (837942760699/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4758356910834079/12770000000000000 : ℚ), (-243607953806340099/615325000000000000 : ℚ), (-805273042571849/515078125000000 : ℚ)]
            pairSlope := ![(10357154542017/9976562500000 : ℚ), (82453852772766909/76915625000000000 : ℚ), (1320351167571849/515078125000000 : ℚ)]
            pairLower := ![(1765/3456 : ℚ), (707/1296 : ℚ), (76735/83328 : ℚ)]
            pairUpper := ![(1643/2592 : ℚ), (1557/2506 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1557762426449/5000000000000 : ℚ),(3115524852899/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2380519206531/5000000000000 : ℚ),(4761038413063/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(787843920561/5000000000000 : ℚ),(1575687841123/10000000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(3188724321/4000000000 : ℚ),(7971810802501/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(713587223923/2500000000000 : ℚ),(2854348895693/10000000000000 : ℚ)⟩, ⟨(2701442644337/10000000000000 : ℚ),(1350721322169/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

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
      (∀ i, u i ∈ Set.Icc ((![1/2,1,1/8,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,1,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,1,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesThirdPart004
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,-1/4,1] : Fin 4 → ℝ) i)) →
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
      ∧ (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,1/8,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfEta19FacesSecondPart000.checkedPacket, HlawkaHalfEta19FacesThirdPart004.checkedPacket⟩

#print axioms solution
