-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_004_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:34:16.687073+00:00
-- url     : https://prove2.me/submissions/9cadf174-f222-4e35-9be8-61f396699435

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
namespace HlawkaHalfEta30HigherFacesFirstPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree HlawkaDualHalfRangeTree

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/10 : ℚ)
private def reserve : ℚ := (27/200 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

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
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-840709639151/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-339478522141/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12491716959121/15625000000000 : ℚ), (0 : ℚ), (66774763030067/2510000000000000 : ℚ)]
            pairSlope := ![(-28116716959121/15625000000000 : ℚ), (1132618110057/15625000000000 : ℚ), (6001606042537/39218750000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (0 : ℚ), (-1/7 : ℚ)]
            pairUpper := ![(-31/56 : ℚ), (25/112 : ℚ), (187/448 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60050688509/10000000000000 : ℚ),(6005068851/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385771047887/10000000000000 : ℚ),(24110690493/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩, ⟨(3236051743/200000000000 : ℚ),(161802587151/10000000000000 : ℚ)⟩, ⟨(904794348983/10000000000000 : ℚ),(113099293623/1250000000000 : ℚ)⟩] }
          { offset := ![(-80276115253441/50000000000000 : ℚ), (-15121064076529/25000000000000 : ℚ), (-11/5 : ℚ), (-143009682633/25000000000000 : ℚ)]
            slope := ![(-16105552903509/6250000000000 : ℚ), (-8231775446229/6250000000000 : ℚ), (16/5 : ℚ), (-334075316547/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-7049992018577/7812500000000 : ℚ), (0 : ℚ), (5347108198677/313750000000000 : ℚ)]
            pairSlope := ![(-14862492018577/7812500000000 : ℚ), (57677761281/1562500000000 : ℚ), (165454866129/1568750000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (0 : ℚ), (-1/7 : ℚ)]
            pairUpper := ![(-31/56 : ℚ), (25/112 : ℚ), (187/448 : ℚ)]
            anchorPowers := ![⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩, ⟨(2749284377549/10000000000000 : ℚ),(54985687551/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26001760477/10000000000000 : ℚ),(13000880239/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4026388225877/5000000000000 : ℚ),(1610555290351/2000000000000 : ℚ)⟩, ⟨(2057943861557/5000000000000 : ℚ),(823177544623/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(167037658273/10000000000000 : ℚ),(83518829137/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(301429483591/2000000000000 : ℚ),(376786854489/2500000000000 : ℚ)⟩, ⟨(82396801829/10000000000000 : ℚ),(8239680183/1000000000000 : ℚ)⟩, ⟨(61066565639/1000000000000 : ℚ),(610665656391/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-22900312467/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-856973818547/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17888783087541/47000000000000 : ℚ), (-6902160501847/470000000000000 : ℚ), (1325077846577/143750000000000 : ℚ)]
            pairSlope := ![(-34185917808021/29375000000000 : ℚ), (2534010967789/14687500000000 : ℚ), (4585050531607/17968750000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (3/32 : ℚ), (-1/28 : ℚ)]
            pairUpper := ![(-11/28 : ℚ), (17/56 : ℚ), (107/224 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1635736603/10000000000000 : ℚ),(408934151/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9738338847/2500000000000 : ℚ),(38953355389/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1311062326921/10000000000000 : ℚ),(655531163461/5000000000000 : ℚ)⟩] }
          { offset := ![(-7646660796627/10000000000000 : ℚ), (-6135950867963/25000000000000 : ℚ), (-11/5 : ℚ), (-4320478841/50000000000000 : ℚ)]
            slope := ![(-9671665829721/6250000000000 : ℚ), (-4427916623529/6250000000000 : ℚ), (16/5 : ℚ), (-18706851269/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-45158638782127/117500000000000 : ℚ), (-4279654795087/470000000000000 : ℚ), (3773438317691/575000000000000 : ℚ)]
            pairSlope := ![(-2031139734141/1835937500000 : ℚ), (1506956900407/14687500000000 : ℚ), (205624293609/1123046875000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (3/32 : ℚ), (-1/28 : ℚ)]
            pairUpper := ![(-11/28 : ℚ), (17/56 : ℚ), (107/224 : ℚ)]
            anchorPowers := ![⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩, ⟨(1115627430537/10000000000000 : ℚ),(557813715269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(196385401/5000000000000 : ℚ),(392770803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(241791645743/500000000000 : ℚ),(4835832914861/10000000000000 : ℚ)⟩, ⟨(553489577941/2500000000000 : ℚ),(442791662353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4676712817/5000000000000 : ℚ),(1870685127/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(233934513/10000000000000 : ℚ),(116967257/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(940230705297/10000000000000 : ℚ),(470115352649/5000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-60446278239/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (1589325111913/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12682162701717/110000000000000 : ℚ), (0 : ℚ), (-45845156470303/570000000000000 : ℚ)]
          pairSlope := ![(-2606205150017/3437500000000 : ℚ), (2638247282909/21250000000000 : ℚ), (331872554797/556640625000 : ℚ)]
          pairLower := ![(-3/4 : ℚ), (0 : ℚ), (1/7 : ℚ)]
          pairUpper := ![(-9/56 : ℚ), (17/56 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4317591301/10000000000000 : ℚ),(2158795651/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72242050541/10000000000000 : ℚ),(36121025271/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-86045336051/25000000000000 : ℚ), (-11/5 : ℚ), (-2673421097/10000000000000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (-9423574771/250000000000 : ℚ), (16/5 : ℚ), (40665228763/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-32799501163/312500000000 : ℚ), (0 : ℚ), (-4903262781427/71250000000000 : ℚ)]
          pairSlope := ![(-1258113306373/1875000000000 : ℚ), (90757804333/1250000000000 : ℚ), (17654070526631/35625000000000 : ℚ)]
          pairLower := ![(-3/4 : ℚ), (0 : ℚ), (1/7 : ℚ)]
          pairUpper := ![(-9/56 : ℚ), (17/56 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(15644606553/10000000000000 : ℚ),(7822303277/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607595703/5000000000000 : ℚ),(1215191407/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(117794684637/10000000000000 : ℚ),(58897342319/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20332614381/10000000000000 : ℚ),(10166307191/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(3951084043/2000000000000 : ℚ),(2469427527/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(28798796817/10000000000000 : ℚ),(14399398409/5000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(317720686931/1250000000000 : ℚ),(2541765495449/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-496314370871/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (6068698516309/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5368251211699/155000000000000 : ℚ), (-20252173664077/310000000000000 : ℚ), (-9500644878717/295000000000000 : ℚ)]
          pairSlope := ![(-19171305446503/38750000000000 : ℚ), (7785852270987/19375000000000 : ℚ), (8495025124747/18437500000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-1/14 : ℚ), (13/28 : ℚ), (67/112 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35451026489/10000000000000 : ℚ),(3545102649/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(275849932559/10000000000000 : ℚ),(3448124157/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(2434199366619/10000000000000 : ℚ),(121709968331/500000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-1437359454253/50000000000000 : ℚ), (-11/5 : ℚ), (-38725022459/12500000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (-1013674987009/6250000000000 : ℚ), (16/5 : ℚ), (219145747417/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-8814231994217/310000000000000 : ℚ), (-7787438472279/155000000000000 : ℚ), (-15309637723969/590000000000000 : ℚ)]
          pairSlope := ![(-15541530552611/38750000000000 : ℚ), (1419744904977/4843750000000 : ℚ), (13506914447201/36875000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-1/14 : ℚ), (13/28 : ℚ), (67/112 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(65334520647/5000000000000 : ℚ),(26133808259/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14081826347/10000000000000 : ℚ),(3520456587/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(1979833959/39062500000 : ℚ),(101367498701/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27393218427/2500000000000 : ℚ),(109572873709/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1931708968267/10000000000000 : ℚ),(482927242067/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-3242021194073/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (20034083130237/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(16260866943843/790000000000000 : ℚ), (-20252173664077/310000000000000 : ℚ), (-18890892987399/80000000000000 : ℚ)]
          pairSlope := ![(-1061850547401/6171875000000 : ℚ), (7785852270987/19375000000000 : ℚ), (1804026225589/2000000000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (3/16 : ℚ), (17/56 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (13/28 : ℚ), (41/56 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7236654451/312500000000 : ℚ),(231572942433/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(910640142283/10000000000000 : ℚ),(227660035571/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩] }
        { offset := ![(-7807688330329/50000000000000 : ℚ), (-72935591561/50000000000000 : ℚ), (-11/5 : ℚ), (-687787001653/25000000000000 : ℚ)]
          slope := ![(-3244753591819/6250000000000 : ℚ), (130570010041/6250000000000 : ℚ), (16/5 : ℚ), (983513321719/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(1325587814633/98750000000000 : ℚ), (-7787438472279/155000000000000 : ℚ), (-3352934582663/15000000000000 : ℚ)]
          pairSlope := ![(-1455869450973/12343750000000 : ℚ), (1419744904977/4843750000000 : ℚ), (606702731509/750000000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (3/16 : ℚ), (17/56 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (13/28 : ℚ), (41/56 : ℚ)]
          anchorPowers := ![⟨(70978984821/1000000000000 : ℚ),(709789848211/10000000000000 : ℚ)⟩, ⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(125052182117/10000000000000 : ℚ),(62526091059/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1622376795909/10000000000000 : ℚ),(162237679591/1000000000000 : ℚ)⟩, ⟨(3264250251/500000000000 : ℚ),(65285005021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491756660859/10000000000000 : ℚ),(24587833043/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(78976546983/1250000000000 : ℚ),(126362475173/2000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7868325447/10000000000000 : ℚ),(983540681/1250000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1843642281001/5000000000000 : ℚ),(3687284562003/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell00Data) spanValid reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-2132311272207/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (15345230111101/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(7679271053/400000000000 : ℚ), (0 : ℚ), (-19365677376567/44500000000000 : ℚ)]
          pairSlope := ![(-1294527117429/5000000000000 : ℚ), (2638247282909/21250000000000 : ℚ), (34555265038119/27812500000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (0 : ℚ), (3/7 : ℚ)]
          pairUpper := ![(1/14 : ℚ), (17/56 : ℚ), (185/224 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152307948013/10000000000000 : ℚ),(76153974007/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139502091919/2000000000000 : ℚ),(174377614899/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(972890226227/10000000000000 : ℚ),(243222556557/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1477339165061/2500000000000 : ℚ),(1181871332049/2000000000000 : ℚ)⟩] }
        { offset := ![(-14150359602667/12500000000000 : ℚ), (-1439458432273/25000000000000 : ℚ), (-11/5 : ℚ), (-3299913957/195312500000 : ℚ)]
          slope := ![(-12666056147839/6250000000000 : ℚ), (1634152366561/6250000000000 : ℚ), (16/5 : ℚ), (703409208267/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(275809133699/20000000000000 : ℚ), (0 : ℚ), (-397580994917991/890000000000000 : ℚ)]
          pairSlope := ![(-1900567274543/10000000000000 : ℚ), (90757804333/1250000000000 : ℚ), (4162800435787/3476562500000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (0 : ℚ), (3/7 : ℚ)]
          pairUpper := ![(1/14 : ℚ), (17/56 : ℚ), (185/224 : ℚ)]
          anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(261719714957/10000000000000 : ℚ),(130859857479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76797997543/10000000000000 : ℚ),(9599749693/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(10213452291/125000000000 : ℚ),(817076183281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(351704604133/10000000000000 : ℚ),(175852302067/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(10382317673/156250000000 : ℚ),(664468331073/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(537440381/2500000000000 : ℚ),(85990461/400000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(27109772717/50000000000 : ℚ),(5421954543401/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-1410001474999/16000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (6568887672413/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1063607207219/70000000000000 : ℚ), (0 : ℚ), (-869675421403449/890000000000000 : ℚ)]
            pairSlope := ![(-120797219157/4375000000000 : ℚ), (2638247282909/21250000000000 : ℚ), (13370907838869/6953125000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (0 : ℚ), (5/7 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (17/56 : ℚ), (409/448 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100714391071/2000000000000 : ℚ),(125892988839/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1492929016457/10000000000000 : ℚ),(746464508229/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1946097376553/2500000000000 : ℚ),(7784389506213/10000000000000 : ℚ)⟩] }
          { offset := ![(-14150359602667/12500000000000 : ℚ), (-29124753001429/50000000000000 : ℚ), (-11/5 : ℚ), (-1698377761623/25000000000000 : ℚ)]
            slope := ![(-12666056147839/6250000000000 : ℚ), (8021448917011/6250000000000 : ℚ), (16/5 : ℚ), (1830961549607/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(543899220621/70000000000000 : ℚ), (0 : ℚ), (-997453117329899/890000000000000 : ℚ)]
            pairSlope := ![(-71252069173/4375000000000 : ℚ), (90757804333/1250000000000 : ℚ), (14226283656431/6953125000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (0 : ℚ), (5/7 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (17/56 : ℚ), (409/448 : ℚ)]
            anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(264770481831/1000000000000 : ℚ),(2647704818311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308795956657/10000000000000 : ℚ),(154397978329/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(802144891701/2000000000000 : ℚ),(2005362229253/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(915480774803/10000000000000 : ℚ),(228870193701/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(851785601447/2500000000000 : ℚ),(3407142405789/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(3735897439527/5000000000000 : ℚ),(1494358975811/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-12599708437579/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (47526326381567/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(532775843111/40000000000000 : ℚ), (0 : ℚ), (-7093202697233/5000000000000 : ℚ)]
            pairSlope := ![(401385778227/5000000000000 : ℚ), (2638247282909/21250000000000 : ℚ), (12093202697233/5000000000000 : ℚ)]
            pairLower := ![(-1/8 : ℚ), (0 : ℚ), (6/7 : ℚ)]
            pairUpper := ![(17/56 : ℚ), (17/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(899979174111/10000000000000 : ℚ),(28124349191/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1080143781399/5000000000000 : ℚ),(2160287562799/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(6544799229361/10000000000000 : ℚ),(3272399614681/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(188446234493/5000000000000 : ℚ),(376892468987/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14150359602667/12500000000000 : ℚ), (-14973989864939/10000000000000 : ℚ), (-11/5 : ℚ), (-6675742053659/50000000000000 : ℚ)]
            slope := ![(-12666056147839/6250000000000 : ℚ), (3070357553403/1250000000000 : ℚ), (16/5 : ℚ), (2913506313317/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(70477664167/9600000000000 : ℚ), (0 : ℚ), (-8628336992179/5000000000000 : ℚ)]
            pairSlope := ![(1452681937567/30000000000000 : ℚ), (90757804333/1250000000000 : ℚ), (13628336992179/5000000000000 : ℚ)]
            pairLower := ![(-1/8 : ℚ), (0 : ℚ), (6/7 : ℚ)]
            pairUpper := ![(17/56 : ℚ), (17/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩, ⟨(1701589757379/2500000000000 : ℚ),(6806359029517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15172141031/250000000000 : ℚ),(606885641241/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(6333028073919/10000000000000 : ℚ),(19790712731/31250000000 : ℚ)⟩, ⟨(7675893883507/10000000000000 : ℚ),(1918973470877/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(728376578329/5000000000000 : ℚ),(1456753156659/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1221237886161/2000000000000 : ℚ),(3053094715403/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(110205905261/5000000000000 : ℚ),(220411810523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-7185541359581/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (6648972141141/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5207263336813/445000000000000 : ℚ), (-2158027099541/44000000000000 : ℚ), (-166810893326417/278000000000000 : ℚ)]
            pairSlope := ![(-458238706247/27812500000000 : ℚ), (4331318598971/13750000000000 : ℚ), (7903058271507/5429687500000 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (3/16 : ℚ), (15/28 : ℚ)]
            pairUpper := ![(5/28 : ℚ), (43/112 : ℚ), (379/448 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(256626477127/5000000000000 : ℚ),(102650590851/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1511130032077/10000000000000 : ℚ),(755565016039/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(56158616207/312500000000 : ℚ),(14376605749/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(1578277254157/2500000000000 : ℚ),(6313109016629/10000000000000 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-35789826571/250000000000 : ℚ), (-11/5 : ℚ), (-3472861569889/50000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (3056612377701/6250000000000 : ℚ), (16/5 : ℚ), (1859067514009/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(5066483880119/890000000000000 : ℚ), (-3892702634421/110000000000000 : ℚ), (-890982926297229/1390000000000000 : ℚ)]
            pairSlope := ![(-32281108713/3476562500000 : ℚ), (1470499599289/6875000000000 : ℚ), (1968036767739/1357421875000 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (3/16 : ℚ), (15/28 : ℚ)]
            pairUpper := ![(5/28 : ℚ), (43/112 : ℚ), (379/448 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(650724119471/10000000000000 : ℚ),(40670257467/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31571468817/1000000000000 : ℚ),(315714688171/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(30566123777/200000000000 : ℚ),(1528306188851/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232383439251/2500000000000 : ℚ),(185906751401/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(169627531351/1250000000000 : ℚ),(1357020250809/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806915967/200000000000 : ℚ),(40345798351/10000000000000 : ℚ)⟩, ⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(146384750141/250000000000 : ℚ),(5855390005641/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-12927267184059/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (48308916979961/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2464008069759/326000000000000 : ℚ), (-8922420898019/82000000000000 : ℚ), (-217891536238191/310000000000000 : ℚ)]
            pairSlope := ![(67811845577/795898437500 : ℚ), (63486010777/128125000000 : ℚ), (30788839076387/19375000000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (9/32 : ℚ), (33/56 : ℚ)]
            pairUpper := ![(2/7 : ℚ), (13/28 : ℚ), (97/112 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(923376227431/10000000000000 : ℚ),(115422028429/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87834394509/400000000000 : ℚ),(1097929931363/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(583897033841/2500000000000 : ℚ),(467117627073/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(1346798743541/2000000000000 : ℚ),(3366996858853/5000000000000 : ℚ)⟩] }
          { offset := ![(-360885428643/5000000000000 : ℚ), (-11673382150581/50000000000000 : ℚ), (-11/5 : ℚ), (-3439059659061/25000000000000 : ℚ)]
            slope := ![(-1908815490337/6250000000000 : ℚ), (855658076033/1250000000000 : ℚ), (16/5 : ℚ), (2973945100597/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(6720599324707/1630000000000000 : ℚ), (-18064708767489/205000000000000 : ℚ), (-238024156196403/310000000000000 : ℚ)]
            pairSlope := ![(9771586881/198974609375 : ℚ), (2400384378357/6406250000000 : ℚ), (312978196503/193750000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (9/32 : ℚ), (33/56 : ℚ)]
            pairUpper := ![(2/7 : ℚ), (13/28 : ℚ), (97/112 : ℚ)]
            anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(530608279571/5000000000000 : ℚ),(1061216559143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(625283574373/10000000000000 : ℚ),(312641787187/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(1069572595041/5000000000000 : ℚ),(2139145190083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(743486275149/5000000000000 : ℚ),(1486972550299/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11186343/39062500000 : ℚ),(2863703809/10000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(920476966693/5000000000000 : ℚ),(1840953933387/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(3156035513143/5000000000000 : ℚ),(6312071026287/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-17930522123343/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (59490250720791/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1010218449839/358000000000000 : ℚ), (-2158027099541/44000000000000 : ℚ), (-19895280597629/16250000000000 : ℚ)]
            pairSlope := ![(1257944719297/6992187500000 : ℚ), (4331318598971/13750000000000 : ℚ), (36145280597629/16250000000000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (3/16 : ℚ), (43/56 : ℚ)]
            pairUpper := ![(43/112 : ℚ), (43/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1280751580237/10000000000000 : ℚ),(640375790119/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270410230549/1000000000000 : ℚ),(2704102305491/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(89866681227/1250000000000 : ℚ),(718933449817/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14532800204161/50000000000000 : ℚ), (-11147048668641/10000000000000 : ℚ), (-11/5 : ℚ), (-5032414346491/25000000000000 : ℚ)]
            slope := ![(-4973792583237/6250000000000 : ℚ), (2506494913633/1250000000000 : ℚ), (16/5 : ℚ), (3863686815969/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(6547996349/3580000000000 : ℚ), (-3892702634421/110000000000000 : ℚ), (-23689554579897/16250000000000 : ℚ)]
            pairSlope := ![(654205196127/5593750000000 : ℚ), (1470499599289/6875000000000 : ℚ), (39939554579897/16250000000000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (3/16 : ℚ), (43/56 : ℚ)]
            pairUpper := ![(43/112 : ℚ), (43/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(660581827461/5000000000000 : ℚ),(1321163654923/10000000000000 : ℚ)⟩, ⟨(2533420151963/5000000000000 : ℚ),(5066840303927/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914984426633/10000000000000 : ℚ),(457492213317/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1243448145809/5000000000000 : ℚ),(2486896291619/10000000000000 : ℚ)⟩, ⟨(3133118642041/5000000000000 : ℚ),(6266237284083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120740212999/625000000000 : ℚ),(386368681597/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8302217/5000000000000 : ℚ),(3320887/2000000000000 : ℚ)⟩, ⟨(9432657517/2000000000000 : ℚ),(23581643793/5000000000000 : ℚ)⟩, ⟨(67099208527/156250000000 : ℚ),(4294349345729/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(467306030239/10000000000000 : ℚ),(2920662689/62500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-25466546333841/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (14874523095883/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7893231467359/250000000000000 : ℚ), (-8922420898019/82000000000000 : ℚ), (-2302824593451/1796875000000 : ℚ)]
            pairSlope := ![(4178583059217/12695312500000 : ℚ), (63486010777/128125000000 : ℚ), (4099699593451/1796875000000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (9/32 : ℚ), (89/112 : ℚ)]
            pairUpper := ![(13/28 : ℚ), (13/28 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(454759755961/2500000000000 : ℚ),(363807804769/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1690286715441/5000000000000 : ℚ),(3380573430883/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1062925807211/2000000000000 : ℚ),(664328629507/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-360885428643/5000000000000 : ℚ), (-61071632208749/50000000000000 : ℚ), (-11/5 : ℚ), (-7569861690967/25000000000000 : ℚ)]
            slope := ![(-1908815490337/6250000000000 : ℚ), (13345572211213/6250000000000 : ℚ), (16/5 : ℚ), (5115682805837/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-2898473183337/125000000000000 : ℚ), (-18064708767489/205000000000000 : ℚ), (-4415681878291/2875000000000 : ℚ)]
            pairSlope := ![(5962709074749/25390625000000 : ℚ), (2400384378357/6406250000000 : ℚ), (7290681878291/2875000000000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (9/32 : ℚ), (89/112 : ℚ)]
            pairUpper := ![(13/28 : ℚ), (13/28 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(555196656443/1000000000000 : ℚ),(5551966564431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(275267697853/2000000000000 : ℚ),(688169244633/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(59650484073/625000000000 : ℚ),(954407745169/10000000000000 : ℚ)⟩, ⟨(3336393052803/5000000000000 : ℚ),(6672786105607/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1278920701459/5000000000000 : ℚ),(2557841402919/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3315254161/5000000000000 : ℚ),(6630508323/10000000000000 : ℚ)⟩, ⟨(172621982327/10000000000000 : ℚ),(21577747791/1250000000000 : ℚ)⟩, ⟨(2396185043467/5000000000000 : ℚ),(958474017387/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell01Data) spanValid reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_range_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-5061944945761/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (26601543281181/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1287150905561/190000000000000 : ℚ), (-18940103231699/95000000000000 : ℚ), (-311591094258401/1670000000000000 : ℚ)]
            pairSlope := ![(-1455647803869/23750000000000 : ℚ), (8447337877223/11875000000000 : ℚ), (3990730809723/5218750000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (3/8 : ℚ), (2/7 : ℚ)]
            pairUpper := ![(5/56 : ℚ), (61/112 : ℚ), (295/448 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90391874031/2500000000000 : ℚ),(2892539969/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241832211647/2000000000000 : ℚ),(302290264559/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(3169538310121/10000000000000 : ℚ),(1584769155061/5000000000000 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-72746627/50000000000000 : ℚ), (-11/5 : ℚ), (-2310199152907/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (-1128674809/6250000000000 : ℚ), (16/5 : ℚ), (1404693267953/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(653542134399/190000000000000 : ℚ), (-8413149320621/47500000000000 : ℚ), (-282608145527513/1670000000000000 : ℚ)]
            pairSlope := ![(-798174822011/23750000000000 : ℚ), (349061739117/593750000000 : ℚ), (8556570818803/13046875000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (3/8 : ℚ), (2/7 : ℚ)]
            pairUpper := ![(5/56 : ℚ), (61/112 : ℚ), (295/448 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(413333/625000000000 : ℚ),(6613329/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26252263101/1250000000000 : ℚ),(210018104809/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(141084351/2500000000000 : ℚ),(112867481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87793329247/1250000000000 : ℚ),(702346633977/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1418313669/78125000000 : ℚ),(181544149633/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(878076437/2000000000000 : ℚ),(2195191093/5000000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(262627866929/1000000000000 : ℚ),(2626278669291/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-11281738490313/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (8859896977943/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(833809894031/125000000000000 : ℚ), (-18940103231699/95000000000000 : ℚ), (-301315455615731/690000000000000 : ℚ)]
            pairSlope := ![(215891205677/3906250000000 : ℚ), (8447337877223/11875000000000 : ℚ), (6477922761877/5390625000000 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (3/8 : ℚ), (13/28 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (61/112 : ℚ), (173/224 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100729807949/1250000000000 : ℚ),(805838463593/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503403237383/2500000000000 : ℚ),(2013612949533/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(151554782513/1250000000000 : ℚ),(242487652021/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1228527102437/2500000000000 : ℚ),(4914108409749/10000000000000 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-1815731015513/50000000000000 : ℚ), (-11/5 : ℚ), (-5870337585263/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (1190338386601/6250000000000 : ℚ), (16/5 : ℚ), (2667033003811/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(83022432661/25000000000000 : ℚ), (-8413149320621/47500000000000 : ℚ), (-30646348794797/69000000000000 : ℚ)]
            pairSlope := ![(5849316613/195312500000 : ℚ), (349061739117/593750000000 : ℚ), (4922834379449/4312500000000 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (3/8 : ℚ), (13/28 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (61/112 : ℚ), (173/224 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(82533227977/5000000000000 : ℚ),(33013291191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133416763301/2500000000000 : ℚ),(106733410641/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(5951691933/100000000000 : ℚ),(595169193301/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266703300381/2000000000000 : ℚ),(666758250953/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5132253321/10000000000000 : ℚ),(2566126661/5000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(858446090429/10000000000000 : ℚ),(85844609043/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105406252401/10000000000000 : ℚ),(52703126201/5000000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(546844545183/1250000000000 : ℚ),(874951272293/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-2455496138807/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (46749219977471/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1924016953/400000000000 : ℚ), (-3258348530093/10000000000000 : ℚ), (-23156973919669/73000000000000 : ℚ)]
            pairSlope := ![(10804402831/156250000000 : ℚ), (3002077891/3125000000 : ℚ), (11433744030191/11406250000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (15/32 : ℚ), (11/28 : ℚ)]
            pairUpper := ![(1/4 : ℚ), (5/8 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175392581343/2000000000000 : ℚ),(219240726679/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212496454443/1000000000000 : ℚ),(2124964544431/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-133475495883/25000000000000 : ℚ), (-11/5 : ℚ), (-3238748351491/25000000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (2548790821/50000000000 : ℚ), (16/5 : ℚ), (2853743761063/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(124024235447/50000000000000 : ℚ), (-1563272083297/5000000000000 : ℚ), (-56221654777311/182500000000000 : ℚ)]
            pairSlope := ![(117013137087/3125000000000 : ℚ), (1337228144623/1562500000000 : ℚ), (4161884585747/4562500000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (15/32 : ℚ), (11/28 : ℚ)]
            pairUpper := ![(1/4 : ℚ), (5/8 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(24268271977/10000000000000 : ℚ),(12134135989/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588863336633/10000000000000 : ℚ),(294431668317/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(19912428289/1250000000000 : ℚ),(159299426313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1426871880531/10000000000000 : ℚ),(356717970133/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(59207678379/5000000000000 : ℚ),(118415356759/10000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(868938726889/2500000000000 : ℚ),(3475754907557/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-20521790117889/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (64826250459267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-36800904513/2500000000000 : ℚ), (-3258348530093/10000000000000 : ℚ), (-17348392010171/30000000000000 : ℚ)]
            pairSlope := ![(51318057707/234375000000 : ℚ), (3002077891/3125000000 : ℚ), (1319117615683/937500000000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (15/32 : ℚ), (61/112 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (5/8 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366460537819/2500000000000 : ℚ),(1465842151277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(736661937037/2500000000000 : ℚ),(2946647748149/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-2804291764707/25000000000000 : ℚ), (-11/5 : ℚ), (-5888320469211/25000000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (2584693759721/6250000000000 : ℚ), (16/5 : ℚ), (860854504117/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-316881907741/32500000000000 : ℚ), (-1563272083297/5000000000000 : ℚ), (-15307019932763/25000000000000 : ℚ)]
            pairSlope := ![(431367017561/3046875000000 : ℚ), (1337228144623/1562500000000 : ℚ), (2166998708301/1562500000000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (15/32 : ℚ), (61/112 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (5/8 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(101974245989/2000000000000 : ℚ),(254935614973/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1070603721673/10000000000000 : ℚ),(535301860837/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(64617343993/500000000000 : ℚ),(1292346879861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538034065073/2500000000000 : ℚ),(2152136260293/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1022054681/5000000000000 : ℚ),(2044109363/10000000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-20967989083899/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (65719691980877/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2573062884819/185000000000000 : ℚ), (-18940103231699/95000000000000 : ℚ), (-887735161193959/1090000000000000 : ℚ)]
            pairSlope := ![(213071593287/925000000000 : ℚ), (8447337877223/11875000000000 : ℚ), (29437336207153/17031250000000 : ℚ)]
            pairLower := ![(1/16 : ℚ), (3/8 : ℚ), (9/14 : ℚ)]
            pairUpper := ![(11/28 : ℚ), (61/112 : ℚ), (397/448 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1497713505991/10000000000000 : ℚ),(187214188249/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2987258726403/10000000000000 : ℚ),(746814681601/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1434463000231/2000000000000 : ℚ),(1793078750289/2500000000000 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-8920155138459/25000000000000 : ℚ), (-11/5 : ℚ), (-12075123737201/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (5726795524623/6250000000000 : ℚ), (16/5 : ℚ), (4378980311961/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-864790939649/92500000000000 : ℚ), (-8413149320621/47500000000000 : ℚ), (-990776426462247/1090000000000000 : ℚ)]
            pairSlope := ![(175552294323/1156250000000 : ℚ), (349061739117/593750000000 : ℚ), (15262261659253/8515625000000 : ℚ)]
            pairLower := ![(1/16 : ℚ), (3/8 : ℚ), (9/14 : ℚ)]
            pairUpper := ![(11/28 : ℚ), (61/112 : ℚ), (397/448 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(1621846388809/10000000000000 : ℚ),(162184638881/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548869260781/5000000000000 : ℚ),(1097738521563/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(2863397762311/10000000000000 : ℚ),(357924720289/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109474507799/500000000000 : ℚ),(2189490155981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1402219671/10000000000000 : ℚ),(175277459/1250000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(608003843543/2500000000000 : ℚ),(2432015374173/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(502980203451/10000000000000 : ℚ),(125745050863/2500000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(679266156253/1000000000000 : ℚ),(6792661562531/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-31632322306547/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (85375587880561/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7664888366233/95000000000000 : ℚ), (-3258348530093/10000000000000 : ℚ), (-439429884491817/470000000000000 : ℚ)]
            pairSlope := ![(340417544639/742187500000 : ℚ), (3002077891/3125000000 : ℚ), (13757991822631/7343750000000 : ℚ)]
            pairLower := ![(13/64 : ℚ), (15/32 : ℚ), (39/56 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (5/8 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2259451593323/10000000000000 : ℚ),(564862898331/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155228341601/400000000000 : ℚ),(1940354270013/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(115547516833/312500000000 : ℚ),(3697520538657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-5188658954947/10000000000000 : ℚ), (-11/5 : ℚ), (-4871101083609/12500000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (7408235875437/6250000000000 : ℚ), (16/5 : ℚ), (6084605543731/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-12196634428837/190000000000000 : ℚ), (-1563272083297/5000000000000 : ℚ), (-125159230641047/117500000000000 : ℚ)]
            pairSlope := ![(513628286049/1484375000000 : ℚ), (1337228144623/1562500000000 : ℚ), (29090857570901/14687500000000 : ℚ)]
            pairLower := ![(13/64 : ℚ), (15/32 : ℚ), (39/56 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (5/8 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(589620335789/2500000000000 : ℚ),(2358481343157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1771309484947/10000000000000 : ℚ),(442827371237/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1852058968859/5000000000000 : ℚ),(3704117937719/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608460554373/2000000000000 : ℚ),(1521151385933/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30465816011/5000000000000 : ℚ),(60931632023/10000000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(3141991863559/10000000000000 : ℚ),(78549796589/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(3648914329701/5000000000000 : ℚ),(7297828659403/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-6952121470257/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (90656050290487/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-73478620274511/730000000000000 : ℚ), (-18940103231699/95000000000000 : ℚ), (-523327860989/390625000000 : ℚ)]
            pairSlope := ![(6046563106339/11406250000000 : ℚ), (8447337877223/11875000000000 : ℚ), (913952860989/390625000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (3/8 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(61/112 : ℚ), (61/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(248290052509/1000000000000 : ℚ),(2482900525091/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2060364779329/5000000000000 : ℚ),(4120729558659/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1164385955667/2000000000000 : ℚ),(181935305573/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(470161964787/2500000000000 : ℚ),(1880647859149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-289478803193/50000000000000 : ℚ), (-66749184426141/50000000000000 : ℚ), (-11/5 : ℚ), (-21744295871823/50000000000000 : ℚ)]
            slope := ![(-336848061881/6250000000000 : ℚ), (14186626162797/6250000000000 : ℚ), (16/5 : ℚ), (6561414166121/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1213653848497/14600000000000 : ℚ), (-8413149320621/47500000000000 : ℚ), (-20198919261141/12500000000000 : ℚ)]
            pairSlope := ![(9474443212647/22812500000000 : ℚ), (349061739117/593750000000 : ℚ), (32698919261141/12500000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (3/8 : ℚ), (23/28 : ℚ)]
            pairUpper := ![(61/112 : ℚ), (61/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13158127417/5000000000000 : ℚ),(5263250967/2000000000000 : ℚ)⟩, ⟨(3034053837551/5000000000000 : ℚ),(6068107675103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494188542541/2500000000000 : ℚ),(395350834033/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8421201547/500000000000 : ℚ),(168424030941/10000000000000 : ℚ)⟩, ⟨(3546656540699/5000000000000 : ℚ),(7093313081399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164035354153/500000000000 : ℚ),(3280707083061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(433411126923/10000000000000 : ℚ),(108352781731/2500000000000 : ℚ)⟩, ⟨(1332181454959/2500000000000 : ℚ),(5328725819837/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(1430730381543/10000000000000 : ℚ),(178841297693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-45968474336761/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (108301379403701/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-78231409484561/370000000000000 : ℚ), (-3258348530093/10000000000000 : ℚ), (-14861843467589/10625000000000 : ℚ)]
            pairSlope := ![(561957118141/722656250000 : ℚ), (3002077891/3125000000 : ℚ), (25486843467589/10625000000000 : ℚ)]
            pairLower := ![(43/128 : ℚ), (15/32 : ℚ), (95/112 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(205216403289/625000000000 : ℚ),(26267699621/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(984557994579/2000000000000 : ℚ),(153837186653/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(1589755590443/2500000000000 : ℚ),(6359022361773/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1678466809/50000000000000 : ℚ), (-18194866054873/12500000000000 : ℚ), (-11/5 : ℚ), (-3010087191169/5000000000000 : ℚ)]
            slope := ![(9765625001/6250000000000 : ℚ), (15055792194091/6250000000000 : ℚ), (16/5 : ℚ), (1641064439641/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-35588578574727/185000000000000 : ℚ), (-1563272083297/5000000000000 : ℚ), (-4510048482511/2656250000000 : ℚ)]
            pairSlope := ![(1917559854871/2890625000000 : ℚ), (1337228144623/1562500000000 : ℚ), (7166298482511/2656250000000 : ℚ)]
            pairLower := ![(43/128 : ℚ), (15/32 : ℚ), (95/112 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(15258789/1000000000000 : ℚ),(152587891/10000000000000 : ℚ)⟩, ⟨(6616314929043/10000000000000 : ℚ),(1654078732261/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2736442901061/10000000000000 : ℚ),(1368221450531/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1505579219409/2000000000000 : ℚ),(3763948048523/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2051330549551/5000000000000 : ℚ),(4102661099103/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152404278513/5000000000000 : ℚ),(304808557027/10000000000000 : ℚ)⟩, ⟨(442570133637/5000000000000 : ℚ),(35405610691/400000000000 : ℚ)⟩, ⟨(5904972295707/10000000000000 : ℚ),(1476243073927/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell10Data) spanValid reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 2 (5/16 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.cell
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-23970233199637/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (71561279289819/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2651276201467/80000000000000 : ℚ), (-2465455935179/5000000000000 : ℚ), (-304207343601831/625000000000000 : ℚ)]
        pairSlope := ![(582811266247/2000000000000 : ℚ), (2425705121/1953125000 : ℚ), (24819634341341/19531250000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (9/16 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(23/56 : ℚ), (79/112 : ℚ), (349/448 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(856079757129/5000000000000 : ℚ),(1712159514259/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(406598177783/1250000000000 : ℚ),(650557084453/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩] }
      { offset := ![(-849623434261/50000000000000 : ℚ), (-2768068649079/50000000000000 : ℚ), (-11/5 : ℚ), (-440927203753/1562500000000 : ℚ)]
        slope := ![(706180516779/6250000000000 : ℚ), (318125959219/1250000000000 : ℚ), (16/5 : ℚ), (4873773861551/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(-940671439733/40000000000000 : ℚ), (-80861789198473/160000000000000 : ℚ), (-627617198031723/1250000000000000 : ℚ)]
        pairSlope := ![(992214717501/5000000000000 : ℚ), (2360955207821/2000000000000 : ℚ), (23863772610839/19531250000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (9/16 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(23/56 : ℚ), (79/112 : ℚ), (349/448 : ℚ)]
        anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(12582130223/500000000000 : ℚ),(251642604461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1282697320007/10000000000000 : ℚ),(160337165001/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(795314898047/10000000000000 : ℚ),(6213397641/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97475477231/400000000000 : ℚ),(304610866347/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(12885819441/10000000000000 : ℚ),(6442909721/5000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(27204705103/250000000000 : ℚ),(1088188204121/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(579865658013/10000000000000 : ℚ),(289932829007/5000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(4497298577097/10000000000000 : ℚ),(2248649288549/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-33535185243221/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (88609037433587/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-20280058877033/205000000000000 : ℚ), (-2465455935179/5000000000000 : ℚ), (-378758751605383/510000000000000 : ℚ)]
        pairSlope := ![(1203664757561/2402343750000 : ℚ), (2425705121/1953125000 : ℚ), (3242468259079/1992187500000 : ℚ)]
        pairLower := ![(15/64 : ℚ), (9/16 : ℚ), (5/8 : ℚ)]
        pairUpper := ![(57/112 : ℚ), (79/112 : ℚ), (191/224 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1197685187257/5000000000000 : ℚ),(479074074903/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1006920879927/2500000000000 : ℚ),(4027683519709/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩] }
      { offset := ![(-849623434261/50000000000000 : ℚ), (-6445594003413/25000000000000 : ℚ), (-11/5 : ℚ), (-20854902334131/50000000000000 : ℚ)]
        slope := ![(706180516779/6250000000000 : ℚ), (4580352713039/6250000000000 : ℚ), (16/5 : ℚ), (6375703833447/6250000000000 : ℚ)]
        radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
        pairOffset := ![(-32985705530551/410000000000000 : ℚ), (-80861789198473/160000000000000 : ℚ), (-208113918083801/255000000000000 : ℚ)]
        pairSlope := ![(7386964448339/19218750000000 : ℚ), (2360955207821/2000000000000 : ℚ), (165490195367/99609375000 : ℚ)]
        pairLower := ![(15/64 : ℚ), (9/16 : ℚ), (5/8 : ℚ)]
        pairUpper := ![(57/112 : ℚ), (79/112 : ℚ), (191/224 : ℚ)]
        anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(1171926182437/10000000000000 : ℚ),(585963091219/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59246881631/312500000000 : ℚ),(1895900212193/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2290176356519/10000000000000 : ℚ),(57254408913/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3187851916723/10000000000000 : ℚ),(796962979181/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(96319919783/10000000000000 : ℚ),(12039989973/1250000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(2222368411897/10000000000000 : ℚ),(1111184205949/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(57580027763/500000000000 : ℚ),(1151600555261/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(6005001448857/10000000000000 : ℚ),(3002500724429/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1100Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1100Data) spanValid reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-43369987174567/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (104364446054011/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17716470779901/106000000000000 : ℚ), (-558321514451663/750000000000000 : ℚ), (-968386078419/1250000000000 : ℚ)]
          pairSlope := ![(22043037694431/33125000000000 : ℚ), (75148438999907/46875000000000 : ℚ), (518436569413/312500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (71/104 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(59/104 : ℚ), (11/14 : ℚ), (47/56 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3097856226753/10000000000000 : ℚ),(1548928113377/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4743838457/10000000000 : ℚ),(4743838457001/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(525946243559/2500000000000 : ℚ),(2103784974237/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(6176636379739/10000000000000 : ℚ),(308831818987/500000000000 : ℚ)⟩] }
        { offset := ![(-6159301761489/50000000000000 : ℚ), (-10537101240333/50000000000000 : ℚ), (-11/5 : ℚ), (-14065107715311/25000000000000 : ℚ)]
          slope := ![(2756610578561/6250000000000 : ℚ), (3987432250587/6250000000000 : ℚ), (16/5 : ℚ), (7832114034271/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-77421252785623/530000000000000 : ℚ), (-610996510933741/750000000000000 : ℚ), (-350724616645303/410000000000000 : ℚ)]
          pairSlope := ![(18047706953627/33125000000000 : ℚ), (38088751205687/23437500000000 : ℚ), (1360828467929/800781250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (71/104 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(59/104 : ℚ), (11/14 : ℚ), (47/56 : ℚ)]
          anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(478959147287/5000000000000 : ℚ),(38316731783/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2557292311873/10000000000000 : ℚ),(1278646155937/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(1993716125293/10000000000000 : ℚ),(996858062647/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(783211403427/2000000000000 : ℚ),(244753563571/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(147397471809/500000000000 : ℚ),(2947949436181/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(815060329691/5000000000000 : ℚ),(1630120659383/10000000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(178386293011/312500000000 : ℚ),(5708361376353/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-48023703631201/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (111358166541787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-35374007625941/155000000000000 : ℚ), (-1266140737610117/1830000000000000 : ℚ), (-94126978345963/97500000000000 : ℚ)]
            pairSlope := ![(1403359104199/1816406250000 : ℚ), (87279233433847/57187500000000 : ℚ), (2885735241781/1523437500000 : ℚ)]
            pairLower := ![(51/128 : ℚ), (71/104 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(471/832 : ℚ), (167/224 : ℚ), (391/448 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(857566136271/2500000000000 : ℚ),(686052909017/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(632716855351/1250000000000 : ℚ),(5061734842809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(83662018521/400000000000 : ℚ),(1045775231513/5000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-21407778942129/50000000000000 : ℚ), (-11/5 : ℚ), (-15836273899241/25000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (6491431932699/6250000000000 : ℚ), (16/5 : ℚ), (8497517883951/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-192592443668173/930000000000000 : ℚ), (-456037629535119/610000000000000 : ℚ), (-1290301390395269/1170000000000000 : ℚ)]
            pairSlope := ![(3551900711723/5449218750000 : ℚ), (1455319205431/953125000000 : ℚ), (18325696198327/9140625000000 : ℚ)]
            pairLower := ![(51/128 : ℚ), (71/104 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(471/832 : ℚ), (167/224 : ℚ), (391/448 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(194616172201/1000000000000 : ℚ),(1946161722011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2879322527133/10000000000000 : ℚ),(1439661263567/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(3245715966349/10000000000000 : ℚ),(64914319327/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169950357679/400000000000 : ℚ),(531094867747/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(263101100693/5000000000000 : ℚ),(526202201387/10000000000000 : ℚ)⟩, ⟨(147397471809/500000000000 : ℚ),(2947949436181/10000000000000 : ℚ)⟩, ⟨(3851621781587/10000000000000 : ℚ),(962905445397/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(161909472807/1000000000000 : ℚ),(1619094728071/10000000000000 : ℚ)⟩, ⟨(3052734813/7812500000 : ℚ),(3907500560641/10000000000000 : ℚ)⟩, ⟨(1617394595337/2500000000000 : ℚ),(6469578381349/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-2311405878601/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (125273905675589/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-32687785343943/95000000000000 : ℚ), (-703940345749963/870000000000000 : ℚ), (-549012916435579/517500000000000 : ℚ)]
            pairSlope := ![(1105950455467/1113281250000 : ℚ), (91649595181963/54375000000000 : ℚ), (3247805710289/1617187500000 : ℚ)]
            pairLower := ![(123/256 : ℚ), (151/208 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(33/52 : ℚ), (11/14 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1651004199/4000000000 : ℚ),(4127510497501/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5694268439799/10000000000000 : ℚ),(28471342199/50000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2863545839493/10000000000000 : ℚ),(1431772919747/5000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(7322349221611/10000000000000 : ℚ),(1830587305403/2500000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-2455124393211/3125000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (9853273660149/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-142363944330227/427500000000000 : ℚ), (-260100083182683/290000000000000 : ℚ), (-212215178275787/172500000000000 : ℚ)]
            pairSlope := ![(17884385504713/20039062500000 : ℚ), (3919038600477/2265625000000 : ℚ), (5814298458899/2695312500000 : ℚ)]
            pairLower := ![(123/256 : ℚ), (151/208 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(33/52 : ℚ), (11/14 : ℚ), (25/28 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3571090026487/10000000000000 : ℚ),(446386253311/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2463318415037/5000000000000 : ℚ),(197065473203/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(478959147287/5000000000000 : ℚ),(38316731783/400000000000 : ℚ)⟩, ⟨(11214336439/31250000000 : ℚ),(3588587660481/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(93345610259/400000000000 : ℚ),(583410064119/2500000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(6958286837507/10000000000000 : ℚ),(1739571709377/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-33983803781029/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (89361541159803/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1353172432129/10000000000000 : ℚ), (-9162475636443/14500000000000 : ℚ), (-1910866593042747/3050000000000000 : ℚ)]
            pairSlope := ![(1761339122179/3125000000000 : ℚ), (13062467300389/9062500000000 : ℚ), (4317368634467/2978515625000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (17/28 : ℚ)]
            pairUpper := ![(55/112 : ℚ), (151/208 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1213707277893/5000000000000 : ℚ),(2427414555787/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(507736029317/1250000000000 : ℚ),(4061888234537/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-7919775446591/50000000000000 : ℚ), (-11/5 : ℚ), (-21179896285017/50000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (3276707093859/6250000000000 : ℚ), (16/5 : ℚ), (6443846064621/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-4530340580129/40000000000000 : ℚ), (-195119746657411/290000000000000 : ℚ), (-2037979360855499/3050000000000000 : ℚ)]
            pairSlope := ![(1099536523309/2500000000000 : ℚ), (160987344973/113281250000 : ℚ), (533958067888/372314453125 : ℚ)]
            pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (17/28 : ℚ)]
            pairUpper := ![(55/112 : ℚ), (151/208 : ℚ), (199/256 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(179994896513/2500000000000 : ℚ),(719979586053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(962722558409/5000000000000 : ℚ),(1925445116819/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(1638353546929/10000000000000 : ℚ),(163835354693/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322192303231/1000000000000 : ℚ),(3221923032311/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(241835509103/10000000000000 : ℚ),(15114719319/625000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(513609370019/5000000000000 : ℚ),(1027218740039/10000000000000 : ℚ)⟩, ⟨(11214336439/31250000000 : ℚ),(3588587660481/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-8801220072153/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (105335964397499/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-43898587147979/185000000000000 : ℚ), (-41371344397737/55000000000000 : ℚ), (-7933899443833/10625000000000 : ℚ)]
            pairSlope := ![(914386130861/1156250000000 : ℚ), (13833329523143/8593750000000 : ℚ), (17152679365717/10625000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (37/56 : ℚ)]
            pairUpper := ![(4/7 : ℚ), (10/13 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(314329288291/1000000000000 : ℚ),(3143292882911/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598499797713/1250000000000 : ℚ),(957599676341/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(429215465197/2000000000000 : ℚ),(1073038662993/5000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-2739017720929/10000000000000 : ℚ), (-11/5 : ℚ), (-28610893369473/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (4774862353131/6250000000000 : ℚ), (16/5 : ℚ), (316955189131/250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-40072428118217/185000000000000 : ℚ), (-18127958211839/22000000000000 : ℚ), (-139179825532709/170000000000000 : ℚ)]
            pairSlope := ![(7758654431997/11562500000000 : ℚ), (14030715133279/8593750000000 : ℚ), (17434982754133/10625000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (37/56 : ℚ)]
            pairUpper := ![(4/7 : ℚ), (10/13 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(622504027483/5000000000000 : ℚ),(1245008054967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1300495153157/5000000000000 : ℚ),(520198061263/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(477486235313/2000000000000 : ℚ),(1193715588283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3961939864137/10000000000000 : ℚ),(1980969932069/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(66371837201/250000000000 : ℚ),(2654873488041/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1668315728341/10000000000000 : ℚ),(834157864171/5000000000000 : ℚ)⟩, ⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩, ⟨(5145585310059/10000000000000 : ℚ),(257279265503/500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-44222458939383/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (105665237103833/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-475647693164961/1990000000000000 : ℚ), (-9162475636443/14500000000000 : ℚ), (-114088598636301/131000000000000 : ℚ)]
            pairSlope := ![(3092871467959/3886718750000 : ℚ), (13062467300389/9062500000000 : ℚ), (1137036674697/639648437500 : ℚ)]
            pairLower := ![(337/832 : ℚ), (21/32 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(129/224 : ℚ), (151/208 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3158747067097/10000000000000 : ℚ),(1579373533549/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4802965322901/10000000000000 : ℚ),(2401482661451/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52062269677/625000000000 : ℚ),(832996314833/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(274062532099/1250000000000 : ℚ),(2192500256793/10000000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
          { offset := ![(-416050303991/5000000000000 : ℚ), (-21407778942129/50000000000000 : ℚ), (-11/5 : ℚ), (-5754928904379/10000000000000 : ℚ)]
            slope := ![(2104918534019/6250000000000 : ℚ), (6491431932699/6250000000000 : ℚ), (16/5 : ℚ), (7955031011387/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1087244568975167/4975000000000000 : ℚ), (-195119746657411/290000000000000 : ℚ), (-1282201496458359/1310000000000000 : ℚ)]
            pairSlope := ![(105171483487161/155468750000000 : ℚ), (160987344973/113281250000 : ℚ), (18950151714501/10234375000000 : ℚ)]
            pairLower := ![(337/832 : ℚ), (21/32 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(129/224 : ℚ), (151/208 : ℚ), (109/128 : ℚ)]
            anchorPowers := ![⟨(378227549081/10000000000000 : ℚ),(189113774541/5000000000000 : ℚ)⟩, ⟨(194616172201/1000000000000 : ℚ),(1946161722011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(653969193679/2500000000000 : ℚ),(2615876774717/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1052459267009/10000000000000 : ℚ),(105245926701/1000000000000 : ℚ)⟩, ⟨(3245715966349/10000000000000 : ℚ),(64914319327/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3977515505693/10000000000000 : ℚ),(1988757752847/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(138663145377/2500000000000 : ℚ),(554652581509/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1710383169279/10000000000000 : ℚ),(1336236851/7812500000 : ℚ)⟩, ⟨(11214336439/31250000000 : ℚ),(3588587660481/10000000000000 : ℚ)⟩, ⟨(5979885804749/10000000000000 : ℚ),(23919543219/40000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-54115387298053/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (120150933331693/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6496904792282083/18250000000000000 : ℚ), (-41371344397737/55000000000000 : ℚ), (-141340723053039/145000000000000 : ℚ)]
            pairSlope := ![(144759581784181/142578125000000 : ℚ), (13833329523143/8593750000000 : ℚ), (4317444539177/2265625000000 : ℚ)]
            pairLower := ![(809/1664 : ℚ), (45/64 : ℚ), (167/224 : ℚ)]
            pairUpper := ![(9/14 : ℚ), (10/13 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1932692403501/5000000000000 : ℚ),(3865384807003/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5461406060531/10000000000000 : ℚ),(1365351515133/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(275243324457/2000000000000 : ℚ),(688108311143/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
          { offset := ![(-4367776084577/25000000000000 : ℚ), (-28849912003019/50000000000000 : ℚ), (-11/5 : ℚ), (-36394448338597/50000000000000 : ℚ)]
            slope := ![(3505174538087/6250000000000 : ℚ), (7969330966031/6250000000000 : ℚ), (16/5 : ℚ), (1869881907803/1250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-6323288655220419/18250000000000000 : ℚ), (-18127958211839/22000000000000 : ℚ), (-161708344987059/145000000000000 : ℚ)]
            pairSlope := ![(130784751721533/142578125000000 : ℚ), (14030715133279/8593750000000 : ℚ), (18306224213347/9062500000000 : ℚ)]
            pairLower := ![(809/1664 : ℚ), (45/64 : ℚ), (167/224 : ℚ)]
            pairUpper := ![(9/14 : ℚ), (10/13 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(2622719273/10000000000 : ℚ),(2622719273001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1654293106299/5000000000000 : ℚ),(3308586212599/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1752587269043/10000000000000 : ℚ),(438146817261/2500000000000 : ℚ)⟩, ⟨(796933096603/2000000000000 : ℚ),(498083185377/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4674704769507/10000000000000 : ℚ),(1168676192377/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(994820300309/10000000000000 : ℚ),(99482030031/1000000000000 : ℚ)⟩, ⟨(647939002551/2000000000000 : ℚ),(809923753189/2500000000000 : ℚ)⟩, ⟨(3052734813/7812500000 : ℚ),(3907500560641/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(608003843543/2500000000000 : ℚ),(2432015374173/10000000000000 : ℚ)⟩, ⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩, ⟨(6522675448261/10000000000000 : ℚ),(3261337724131/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell1101Data) spanValid reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_range_split 2 cell1100Proof cell1101Proof

private def cell111Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-45231921162789/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (107193848091209/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4923293482921/23600000000000 : ℚ), (-2465455935179/5000000000000 : ℚ), (-841094885583609/790000000000000 : ℚ)]
          pairSlope := ![(14034594895349/18437500000000 : ℚ), (2425705121/1953125000 : ℚ), (12491967663273/6171875000000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (9/16 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (79/112 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1615425755813/5000000000000 : ℚ),(3230851511627/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4872447640509/10000000000000 : ℚ),(487244764051/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(4051237758979/5000000000000 : ℚ),(8102475517959/10000000000000 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-453425821749/625000000000 : ℚ), (-11/5 : ℚ), (-7385095407131/12500000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (9328137447933/6250000000000 : ℚ), (16/5 : ℚ), (8099973433549/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-111344435361201/590000000000000 : ℚ), (-80861789198473/160000000000000 : ℚ), (-244349682781117/197500000000000 : ℚ)]
          pairSlope := ![(11881910676629/18437500000000 : ℚ), (2360955207821/2000000000000 : ℚ), (3364701554683/1542968750000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (9/16 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (79/112 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3297642339991/10000000000000 : ℚ),(412205292499/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537097847791/2000000000000 : ℚ),(671372309739/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(2332034361983/5000000000000 : ℚ),(4664068723967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2024993358387/5000000000000 : ℚ),(161999468671/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(328077662401/10000000000000 : ℚ),(164038831201/5000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(159314767531/400000000000 : ℚ),(995717297069/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(506373368337/2500000000000 : ℚ),(2025493473349/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(7828242393627/10000000000000 : ℚ),(1957060598407/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-59241787444907/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (25454872926923/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-209512479144787/565000000000000 : ℚ), (-2465455935179/5000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(943384445479/882812500000 : ℚ), (2425705121/1953125000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(29/64 : ℚ), (9/16 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (79/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4231556246063/10000000000000 : ℚ),(264472265379/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2892599196241/5000000000000 : ℚ),(5785198392483/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849623434261/50000000000000 : ℚ), (-15834819873197/10000000000000 : ℚ), (-11/5 : ℚ), (-8087320159199/10000000000000 : ℚ)]
          slope := ![(706180516779/6250000000000 : ℚ), (3190644539581/1250000000000 : ℚ), (16/5 : ℚ), (10051481785431/6250000000000 : ℚ)]
          radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
          pairOffset := ![(-82682765811469/226000000000000 : ℚ), (-80861789198473/160000000000000 : ℚ), (-1113662275869/625000000000 : ℚ)]
          pairSlope := ![(17350061174747/17656250000000 : ℚ), (2360955207821/2000000000000 : ℚ), (1738662275869/625000000000 : ℚ)]
          pairLower := ![(29/64 : ℚ), (9/16 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (79/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(38619247011/5000000000000 : ℚ),(77238494023/10000000000000 : ℚ)⟩, ⟨(3598822698453/5000000000000 : ℚ),(7197645396907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459506827227/1250000000000 : ℚ),(3676054617817/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(353090258389/10000000000000 : ℚ),(35309025839/1000000000000 : ℚ)⟩, ⟨(997076418619/1250000000000 : ℚ),(7976611348953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1005148178543/2000000000000 : ℚ),(1256435223179/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(158828221257/2000000000000 : ℚ),(397070553143/5000000000000 : ℚ)⟩, ⟨(1586324697091/10000000000000 : ℚ),(396581174273/2500000000000 : ℚ)⟩, ⟨(6522675448261/10000000000000 : ℚ),(3261337724131/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(1636360637053/5000000000000 : ℚ),(3272721274107/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/2 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-63353222630751/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (132826561137743/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-72711298444043/181000000000000 : ℚ), (-558321514451663/750000000000000 : ℚ), (-2507470089291/2000000000000 : ℚ)]
            pairSlope := ![(15704455014391/14140625000000 : ℚ), (75148438999907/46875000000000 : ℚ), (2311341492243/1035156250000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (71/104 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(73/104 : ℚ), (11/14 : ℚ), (53/56 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4525230187909/10000000000000 : ℚ),(452523018791/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3018785480403/5000000000000 : ℚ),(6037570960807/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(755659554533/2000000000000 : ℚ),(1889148886333/5000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(214872865637/250000000000 : ℚ),(8594914625481/10000000000000 : ℚ)⟩] }
          { offset := ![(-6159301761489/50000000000000 : ℚ), (-9826178209843/10000000000000 : ℚ), (-11/5 : ℚ), (-43720352334007/50000000000000 : ℚ)]
            slope := ![(2756610578561/6250000000000 : ℚ), (2298311212169/1250000000000 : ℚ), (16/5 : ℚ), (10605778096539/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-11318121689241/28281250000000 : ℚ), (-610996510933741/750000000000000 : ℚ), (-1867517157919/1250000000000 : ℚ)]
            pairSlope := ![(14553133124803/14140625000000 : ℚ), (38088751205687/23437500000000 : ℚ), (4081824789539/1656250000000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (71/104 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(73/104 : ℚ), (11/14 : ℚ), (53/56 : ℚ)]
            anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(993644371227/2500000000000 : ℚ),(3974577484909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(2872889015211/5000000000000 : ℚ),(5745778030423/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5302889048269/10000000000000 : ℚ),(530288904827/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(983063346001/10000000000000 : ℚ),(491531673001/5000000000000 : ℚ)⟩, ⟨(147397471809/500000000000 : ℚ),(2947949436181/10000000000000 : ℚ)⟩, ⟨(2734493342171/5000000000000 : ℚ),(5468986684343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3222006903663/10000000000000 : ℚ),(201375431479/625000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(8384575819727/10000000000000 : ℚ),(524035988733/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-75208619858719/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (148147158086917/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-940048659885353/1655000000000000 : ℚ), (-558321514451663/750000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(35433425573637/25859375000000 : ℚ), (75148438999907/46875000000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (71/104 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(10/13 : ℚ), (11/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5372044275621/10000000000000 : ℚ),(2686022137811/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6733961731223/10000000000000 : ℚ),(841745216403/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-6159301761489/50000000000000 : ℚ), (-85944779835857/50000000000000 : ℚ), (-11/5 : ℚ), (-53379351256041/50000000000000 : ℚ)]
            slope := ![(2756610578561/6250000000000 : ℚ), (16879066849233/6250000000000 : ℚ), (16/5 : ℚ), (12165827727033/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-1976586513606331/3310000000000000 : ℚ), (-610996510933741/750000000000000 : ℚ), (-163956128011/85937500000 : ℚ)]
            pairSlope := ![(17296952744487/12929687500000 : ℚ), (38088751205687/23437500000000 : ℚ), (249893628011/85937500000 : ℚ)]
            pairLower := ![(73/128 : ℚ), (71/104 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(10/13 : ℚ), (11/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(3906580901629/5000000000000 : ℚ),(7813161803259/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2426334148001/5000000000000 : ℚ),(4852668296003/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(1054941678077/1250000000000 : ℚ),(8439533424617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1520728465879/2500000000000 : ℚ),(6082913863517/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41447778481/250000000000 : ℚ),(1657911139241/10000000000000 : ℚ)⟩, ⟨(147397471809/500000000000 : ℚ),(2947949436181/10000000000000 : ℚ)⟩, ⟨(7501063719889/10000000000000 : ℚ),(750106371989/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩, ⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-60798947274783/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (129393191018377/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2692793284610391/6310000000000000 : ℚ), (-161007112468821/235000000000000 : ℚ), (-5939684549171/5000000000000 : ℚ)]
            pairSlope := ![(113622236714259/98593750000000 : ℚ), (22361807307749/14687500000000 : ℚ), (20253138751769/9375000000000 : ℚ)]
            pairLower := ![(207/416 : ℚ), (21/32 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (10/13 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4342781948197/10000000000000 : ℚ),(2171390974099/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5881508682653/10000000000000 : ℚ),(2940754341327/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(73346905399/500000000000 : ℚ),(1466938107981/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(5480464117459/10000000000000 : ℚ),(274023205873/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
          { offset := ![(-6159301761489/50000000000000 : ℚ), (-9826178209843/10000000000000 : ℚ), (-11/5 : ℚ), (-2083801709821/2500000000000 : ℚ)]
            slope := ![(2756610578561/6250000000000 : ℚ), (2298311212169/1250000000000 : ℚ), (16/5 : ℚ), (10262293111091/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-2708156103081381/6310000000000000 : ℚ), (-347754938104927/470000000000000 : ℚ), (-14036705199469/10000000000000 : ℚ)]
            pairSlope := ![(212540254549623/197187500000000 : ℚ), (11187049155347/7343750000000 : ℚ), (4434155710229/1875000000000 : ℚ)]
            pairLower := ![(207/416 : ℚ), (21/32 : ℚ), (45/56 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (10/13 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(1116611160209/2500000000000 : ℚ),(4466444640837/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3788730381491/10000000000000 : ℚ),(947182595373/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(2872889015211/5000000000000 : ℚ),(5745778030423/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1026229311109/2000000000000 : ℚ),(2565573277773/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(214307042587/2000000000000 : ℚ),(133941901617/1250000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(248340963647/500000000000 : ℚ),(4966819272941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(851785601447/2500000000000 : ℚ),(3407142405789/10000000000000 : ℚ)⟩, ⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩, ⟨(325362934067/400000000000 : ℚ),(2033518337919/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-74250442781253/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (146943266069523/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6976977734322303/11390000000000000 : ℚ), (-161007112468821/235000000000000 : ℚ), (-10446638826849/6875000000000 : ℚ)]
            pairSlope := ![(255442962637681/177968750000000 : ℚ), (22361807307749/14687500000000 : ℚ), (17321638826849/6875000000000 : ℚ)]
            pairLower := ![(491/832 : ℚ), (21/32 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (10/13 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2651801527901/5000000000000 : ℚ),(5303603055803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1669809841699/2500000000000 : ℚ),(6679239366797/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18759659139/80000000000 : ℚ),(293119674047/1250000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-6159301761489/50000000000000 : ℚ), (-85944779835857/50000000000000 : ℚ), (-11/5 : ℚ), (-52588828863051/50000000000000 : ℚ)]
            slope := ![(2756610578561/6250000000000 : ℚ), (16879066849233/6250000000000 : ℚ), (16/5 : ℚ), (12041672332767/6250000000000 : ℚ)]
            radius := ![(1/6250000000000 : ℚ), (1/6250000000000 : ℚ), (0 : ℚ), (1/6250000000000 : ℚ)]
            pairOffset := ![(-7422891689782421/11390000000000000 : ℚ), (-347754938104927/470000000000000 : ℚ), (-6420561025981/3437500000000 : ℚ)]
            pairSlope := ![(126154666234051/88984375000000 : ℚ), (11187049155347/7343750000000 : ℚ), (9858061025981/3437500000000 : ℚ)]
            pairLower := ![(491/832 : ℚ), (21/32 : ℚ), (101/112 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (10/13 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(55993652377/1000000000000 : ℚ),(559936523771/10000000000000 : ℚ)⟩, ⟨(3906580901629/5000000000000 : ℚ),(7813161803259/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(597600327989/1250000000000 : ℚ),(4780802623913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(4307204029/31250000000 : ℚ),(1378305289281/10000000000000 : ℚ)⟩, ⟨(1054941678077/1250000000000 : ℚ),(8439533424617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6020836166383/10000000000000 : ℚ),(376302260399/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(924775115643/5000000000000 : ℚ),(1849550231287/10000000000000 : ℚ)⟩, ⟨(6494740767/25000000000 : ℚ),(2597896306801/10000000000000 : ℚ)⟩, ⟨(7183411135433/10000000000000 : ℚ),(3591705567717/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(577772532301/1250000000000 : ℚ),(4622180258409/10000000000000 : ℚ)⟩, ⟨(2159490396119/5000000000000 : ℚ),(4318980792239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredRange (span.lower:ℝ) (span.upper:ℝ) (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfRangeTree.sound_checked (tree := cell111Data) spanValid reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hUQ : boxUpper = (![0,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/10:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(27/200:ℝ) := by norm_num [reserve]
  have hpL : (span.lower:ℝ)=(11/4:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.lower]
  have hpU : (span.upper:ℝ)=(16/5:ℝ) := by norm_num [span,HlawkaDualHalfRangeTree.Exponents.upper]
  simpa only [HlawkaDualHalfClosedTree.CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta30HigherFacesFirstPart000
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfEta30HigherFacesFirstPart000.checkedPacket

#print axioms solution
