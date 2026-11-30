-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_001
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:52:00.139061+00:00
-- url     : https://prove2.me/submissions/db2e5838-bfdb-43e7-aaeb-9812bf58780a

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
namespace HlawkaHalfEta19FacesThirdPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-33087590254799/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-124544864784033/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10972781331047/17312500000000 : ℚ), (251653817607073/17330000000000000 : ℚ), (269850543672531/11674281250000000 : ℚ)]
          pairSlope := ![(-28285281331047/17312500000000 : ℚ), (-37100916392421/270781250000000 : ℚ), (-3470017779415719/11674281250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/119 : ℚ), (-43/81 : ℚ)]
          pairUpper := ![(-1207/2592 : ℚ), (3/32 : ℚ), (569/7616 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(973164419257/10000000000000 : ℚ),(486582209629/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2306386384889/10000000000000 : ℚ),(230638638489/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩]
          upperPowers := ![⟨(39686715557/312500000000 : ℚ),(50798995913/400000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(4540570237/5000000000000 : ℚ),(363245619/400000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-13048992016071/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-48597894543781/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-27817642647803/43281250000000 : ℚ), (118868074821127/8665000000000000 : ℚ), (83391798781842723/3735770000000000000 : ℚ)]
          pairSlope := ![(-71098892647803/43281250000000 : ℚ), (-35321702699829/270781250000000 : ℚ), (-8408634157459683/29185703125000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/119 : ℚ), (-43/81 : ℚ)]
          pairUpper := ![(-1207/2592 : ℚ), (3/32 : ℚ), (569/7616 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(932070858289/10000000000000 : ℚ),(93207085829/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441799041307/2000000000000 : ℚ),(276124400817/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1222358932369/10000000000000 : ℚ),(122235893237/1000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(24926407/31250000000 : ℚ),(7976450241/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-2231076356443/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-2512388848383/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1861729236349901/6460000000000000 : ℚ), (118960876982043/8020000000000000 : ℚ), (6332919998777093/215056250000000000 : ℚ)]
          pairSlope := ![(-426879193418433/403750000000000 : ℚ), (-10535960460459/501250000000000 : ℚ), (-3317112305185077/26882031250000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-445/1904 : ℚ), (-251/648 : ℚ)]
          pairUpper := ![(-407/1296 : ℚ), (3/16 : ℚ), (649/3808 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328099464181/10000000000000 : ℚ),(164049732091/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581571492681/5000000000000 : ℚ),(1163142985363/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(197456429993/10000000000000 : ℚ),(98728214997/5000000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(219200431687/5000000000000 : ℚ),(3507206907/80000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(84174189657/10000000000000 : ℚ),(42087094829/5000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-4311736155647/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-24020077675979/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1153998427401/4000000000000 : ℚ), (55063746858049/4010000000000000 : ℚ), (2396557504956831/86022500000000000 : ℚ)]
          pairSlope := ![(-1313007907851/1250000000000 : ℚ), (-992940881499/50125000000000 : ℚ), (-254323211340681/2150562500000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-445/1904 : ℚ), (-251/648 : ℚ)]
          pairUpper := ![(-407/1296 : ℚ), (3/16 : ℚ), (649/3808 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(307981153973/10000000000000 : ℚ),(153990576987/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34119428517/312500000000 : ℚ),(218364342509/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(183614060173/10000000000000 : ℚ),(91807030087/5000000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(82746735059/2000000000000 : ℚ),(12929177353/312500000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(240772207/31250000000 : ℚ),(77047106241/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-3203822749301/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-28634096561301/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2116720846731/25562500000000 : ℚ), (251653817607073/17330000000000000 : ℚ), (6847796419807333/273125000000000000 : ℚ)]
          pairSlope := ![(-184972917053277/255625000000000 : ℚ), (-37100916392421/270781250000000 : ℚ), (139032568731609/1066894531250000 : ℚ)]
          pairLower := ![(-3/4 : ℚ), (-43/119 : ℚ), (-4/27 : ℚ)]
          pairUpper := ![(-77/648 : ℚ), (3/32 : ℚ), (1459/3808 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4711504043/500000000000 : ℚ),(94230080861/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(530261047431/10000000000000 : ℚ),(66282630929/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(57660687113/10000000000000 : ℚ),(28830343557/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(31788676161/10000000000000 : ℚ),(15894338081/5000000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(750010858201/10000000000000 : ℚ),(375005429101/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-1210047981097/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-10700335580319/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-335178853339083/4090000000000000 : ℚ), (118868074821127/8665000000000000 : ℚ), (12953699705135381/546250000000000000 : ℚ)]
          pairSlope := ![(-182442974199201/255625000000000 : ℚ), (-35321702699829/270781250000000 : ℚ), (2128528207211679/17070312500000000 : ℚ)]
          pairLower := ![(-3/4 : ℚ), (-43/119 : ℚ), (-4/27 : ℚ)]
          pairUpper := ![(-77/648 : ℚ), (3/32 : ℚ), (1459/3808 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10803999831/1250000000000 : ℚ),(86431998649/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243189445007/5000000000000 : ℚ),(97275778003/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(13102514029/2500000000000 : ℚ),(52410056117/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(14288552419/5000000000000 : ℚ),(28577104839/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(714883821199/10000000000000 : ℚ),(1787209553/25000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-303295337019/200000000000000 : ℚ), (-17/10 : ℚ), (-185517509791/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-6490332412083/200000000000000 : ℚ), (27/10 : ℚ), (-4762698462693/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-75559717014843/60430000000000000 : ℚ), (118960876982043/8020000000000000 : ℚ), (4814976408493837/501190000000000000 : ℚ)]
          pairSlope := ![(-9564300441063/23605468750000 : ℚ), (-10535960460459/501250000000000 : ℚ), (911789998476903/3915546875000000 : ℚ)]
          pairLower := ![(-75/128 : ℚ), (-445/1904 : ℚ), (-35/864 : ℚ)]
          pairUpper := ![(-1/324 : ℚ), (3/16 : ℚ), (851/1904 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1091279469/2000000000000 : ℚ),(2728198673/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(30047835241/2500000000000 : ℚ),(24038268193/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88198119679/10000000000000 : ℚ),(68904781/7812500000 : ℚ)⟩]
          lowerPowers := ![⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(197456429993/10000000000000 : ℚ),(98728214997/5000000000000 : ℚ)⟩, ⟨(869694291/5000000000000 : ℚ),(1739388583/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(832719/5000000000000 : ℚ),(1665439/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(568432718553/5000000000000 : ℚ),(1136865437107/10000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-109658053789/80000000000000 : ℚ), (-7/4 : ℚ), (-66467042947/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-464356510409/16000000000000 : ℚ), (11/4 : ℚ), (-337663669673/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-18392311481611/15107500000000000 : ℚ), (55063746858049/4010000000000000 : ℚ), (1154066897980209/125297500000000000 : ℚ)]
          pairSlope := ![(-186241234226949/472109375000000 : ℚ), (-992940881499/50125000000000 : ℚ), (1751915777355009/7831093750000000 : ℚ)]
          pairLower := ![(-75/128 : ℚ), (-445/1904 : ℚ), (-35/864 : ℚ)]
          pairUpper := ![(-1/324 : ℚ), (3/16 : ℚ), (851/1904 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4747645923/10000000000000 : ℚ),(1186911481/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(105535570547/10000000000000 : ℚ),(26383892637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76741743107/10000000000000 : ℚ),(19185435777/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(183614060173/10000000000000 : ℚ),(91807030087/5000000000000 : ℚ)⟩, ⟨(1481747933/10000000000000 : ℚ),(740873967/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1247387/10000000000000 : ℚ),(311847/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1091998882919/10000000000000 : ℚ),(27299972073/250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-45085287986803/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-151331374158579/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3497817670101/4140625000000 : ℚ), (-1532555043845151/14320937500000000 : ℚ), (5669291501029987/103830000000000000 : ℚ)]
          pairSlope := ![(-7638442670101/4140625000000 : ℚ), (-7767169740702477/14320937500000000 : ℚ), (-21166882484069/811171875000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/81 : ℚ), (-43/119 : ℚ)]
          pairUpper := ![(-75/128 : ℚ), (-445/1904 : ℚ), (41/128 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1326037881963/10000000000000 : ℚ),(331509470491/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(700608213697/2500000000000 : ℚ),(2802432854789/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(197456429993/10000000000000 : ℚ),(98728214997/5000000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-17882778714119/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-59389399281091/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3560099255983/4140625000000 : ℚ), (-48142765017220847/458270000000000000 : ℚ), (2686715876904053/51915000000000000 : ℚ)]
          pairSlope := ![(-7700724255983/4140625000000 : ℚ), (-15124297392775179/28641875000000000 : ℚ), (-4086153916411/162234375000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-43/81 : ℚ), (-43/119 : ℚ)]
          pairUpper := ![(-75/128 : ℚ), (-445/1904 : ℚ), (41/128 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1277341336721/10000000000000 : ℚ),(638670668361/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134975907457/500000000000 : ℚ),(2699518149141/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(183614060173/10000000000000 : ℚ),(91807030087/5000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-16799967679463/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-81281204364339/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25886867709511/62500000000000 : ℚ), (-1405052570574321/54220000000000000 : ℚ), (66467922734917/1585000000000000 : ℚ)]
          pairSlope := ![(-4735775574947/3906250000000 : ℚ), (-1804989602990259/6777500000000000 : ℚ), (11756624581807/123828125000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-251/648 : ℚ), (-445/1904 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (-101/952 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494116696453/10000000000000 : ℚ),(247058348227/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376301872057/2500000000000 : ℚ),(1505207488229/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(197456429993/10000000000000 : ℚ),(98728214997/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-6542884031863/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-31320645857391/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-104091900077247/250000000000000 : ℚ), (-42200900953443/1694375000000000 : ℚ), (62942508590667/1585000000000000 : ℚ)]
          pairSlope := ![(-2358949840293/1953125000000 : ℚ), (-107797761386973/423593750000000 : ℚ), (1413947305589/15478515625000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-251/648 : ℚ), (-445/1904 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (-101/952 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(467348859417/10000000000000 : ℚ),(233674429709/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142366572079/1000000000000 : ℚ),(1423665720791/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(183614060173/10000000000000 : ℚ),(91807030087/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-6382682764773/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (-8838600951087/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2928949557149929/15490000000000000 : ℚ), (-1272324580226877/37770800000000000 : ℚ), (948535279734087/149990000000000000 : ℚ)]
          pairSlope := ![(-454965118095663/484062500000000 : ℚ), (-8016211953429687/23606750000000000 : ℚ), (70217739274599/234359375000000 : ℚ)]
          pairLower := ![(-529/648 : ℚ), (-129/281 : ℚ), (-5/238 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (-101/952 : ℚ), (121/240 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46931490917/2500000000000 : ℚ),(187725963669/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102298622119/1250000000000 : ℚ),(818388976953/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(578199615651/1000000000000 : ℚ),(5781996156511/10000000000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(18464657/625000000000 : ℚ),(295434513/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(196725274621/1250000000000 : ℚ),(1573802196969/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-2441634240273/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (-16726715898739/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1460714366056637/7745000000000000 : ℚ), (-962155571161637/29508437500000000 : ℚ), (916000999766467/149990000000000000 : ℚ)]
          pairSlope := ![(-451216599145047/484062500000000 : ℚ), (-965099183305327/2950843750000000 : ℚ), (542847092318853/1874875000000000 : ℚ)]
          pairLower := ![(-529/648 : ℚ), (-129/281 : ℚ), (-5/238 : ℚ)]
          pairUpper := ![(-7/32 : ℚ), (-101/952 : ℚ), (121/240 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43600611433/2500000000000 : ℚ),(174402445733/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190076317031/2500000000000 : ℚ),(1216488429/16000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5723633698281/10000000000000 : ℚ),(2861816849141/5000000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(60886483/2500000000000 : ℚ),(243545933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(1520823636461/10000000000000 : ℚ),(760411818231/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-23176661400819/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-99535064988501/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11459605282507469/20895000000000000 : ℚ), (-7589495997519287/47474375000000000 : ℚ), (-132214636256503/3846000000000000 : ℚ)]
            pairSlope := ![(-77823465741783/54414062500000 : ℚ), (-30474725925687669/47474375000000000 : ℚ), (25317230052257/60093750000000 : ℚ)]
            pairLower := ![(-143/162 : ℚ), (-43/81 : ℚ), (11/130 : ℚ)]
            pairUpper := ![(-4973/10368 : ℚ), (-1449/4496 : ℚ), (35/64 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(681666511787/10000000000000 : ℚ),(170416627947/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1843241944231/10000000000000 : ℚ),(230405243029/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(1270905323/1000000000000 : ℚ),(12709053231/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1375603812823/10000000000000 : ℚ),(171950476603/1250000000000 : ℚ)⟩, ⟨(9403372049/200000000000 : ℚ),(470168602451/10000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-9080284907019/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-7716751263639/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-23152496434311509/41790000000000000 : ℚ), (-119817624143298387/759590000000000000 : ℚ), (-214640426329417/6410000000000000 : ℚ)]
            pairSlope := ![(-19473471514467/13603515625000 : ℚ), (-29780450838618849/47474375000000000 : ℚ), (4096488573619/10015625000000 : ℚ)]
            pairLower := ![(-143/162 : ℚ), (-43/81 : ℚ), (11/130 : ℚ)]
            pairUpper := ![(-4973/10368 : ℚ), (-1449/4496 : ℚ), (35/64 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(648591779071/10000000000000 : ℚ),(2533561637/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(438451776343/2500000000000 : ℚ),(1753807105373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(5616369467/5000000000000 : ℚ),(2246547787/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10359280073/78125000000 : ℚ),(265197569869/2000000000000 : ℚ)⟩, ⟨(17771566841/400000000000 : ℚ),(222144585513/5000000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-303295337019/200000000000000 : ℚ), (-17/10 : ℚ), (-6819872597331/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-6490332412083/200000000000000 : ℚ), (27/10 : ℚ), (-9215095945221/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-805815289323169/3280000000000000 : ℚ), (-9314044478863833/183770000000000000 : ℚ), (-763694444869489/8805000000000000 : ℚ)]
            pairSlope := ![(-46200286543869/51250000000000 : ℚ), (-7586644731691851/22971250000000000 : ℚ), (7680929816183/13757812500000 : ℚ)]
            pairLower := ![(-3661/5184 : ℚ), (-251/648 : ℚ), (709/4160 : ℚ)]
            pairUpper := ![(-1693/5184 : ℚ), (-417/2248 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40116897631/2000000000000 : ℚ),(50146122039/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(30047835241/2500000000000 : ℚ),(24038268193/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(853249624557/10000000000000 : ℚ),(426624812279/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(977380783291/2500000000000 : ℚ),(781904626633/2000000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(84176883417/10000000000000 : ℚ),(42088441709/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48727968547/1000000000000 : ℚ),(487279685471/10000000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-109658053789/80000000000000 : ℚ), (-7/4 : ℚ), (-522415961863/16000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-464356510409/16000000000000 : ℚ), (11/4 : ℚ), (-17460627551851/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4817848619473091/19680000000000000 : ℚ), (-1802256999971937/36754000000000000 : ℚ), (-150034713232909/1761000000000000 : ℚ)]
            pairSlope := ![(-18259306888257/20500000000000 : ℚ), (-7276776129812727/22971250000000000 : ℚ), (29997756862567/55031250000000 : ℚ)]
            pairLower := ![(-3661/5184 : ℚ), (-251/648 : ℚ), (709/4160 : ℚ)]
            pairUpper := ![(-1693/5184 : ℚ), (-417/2248 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37315425847/2000000000000 : ℚ),(46644282309/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(105535570547/10000000000000 : ℚ),(26383892637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9920811109/125000000000 : ℚ),(793664888721/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1921058226661/5000000000000 : ℚ),(3842116453323/10000000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(3852480879/500000000000 : ℚ),(77049617581/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(460763325867/10000000000000 : ℚ),(115190831467/2500000000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-18447307739963/200000000000000 : ℚ), (-17/10 : ℚ), (-2528687453049/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-86212164366657/200000000000000 : ℚ), (27/10 : ℚ), (-4934059119963/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1063726101881123/11990000000000000 : ℚ), (2936761932233/108880000000000 : ℚ), (4181211756959903/73070000000000000 : ℚ)]
          pairSlope := ![(-55427913433251/93671875000000 : ℚ), (1686868363269/85062500000000 : ℚ), (82142283838491/570859375000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-79/324 : ℚ), (-79/324 : ℚ)]
          pairUpper := ![(-421/2592 : ℚ), (9/32 : ℚ), (59/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(542567874703/10000000000000 : ℚ),(33910492169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37186580191/5000000000000 : ℚ),(74373160383/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(319304312469/2000000000000 : ℚ),(798260781173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228428662961/5000000000000 : ℚ),(456857325923/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36958741179/5000000000000 : ℚ),(73917482359/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-7196910067337/80000000000000 : ℚ), (-7/4 : ℚ), (-950880747793/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-33278323069893/80000000000000 : ℚ), (11/4 : ℚ), (-9178782023279/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1046640959130927/11990000000000000 : ℚ), (343457558000867/13610000000000000 : ℚ), (3990496005766017/73070000000000000 : ℚ)]
          pairSlope := ![(-216943192708371/374687500000000 : ℚ), (4017859771941/212656250000000 : ℚ), (79562746294047/570859375000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-79/324 : ℚ), (-79/324 : ℚ)]
          pairUpper := ![(-421/2592 : ℚ), (9/32 : ℚ), (59/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(64258125601/1250000000000 : ℚ),(514065004809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16980013353/2500000000000 : ℚ),(67920053413/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1512651048631/10000000000000 : ℚ),(189081381079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208608682347/5000000000000 : ℚ),(83443472939/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13499246163/2000000000000 : ℚ),(2109257213/312500000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-622206857921/40000000000000 : ℚ), (-17/10 : ℚ), (-9291033113/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-5621821963263/40000000000000 : ℚ), (27/10 : ℚ), (-722990382093/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2142230877411/790000000000000 : ℚ), (12723307246767/770000000000000 : ℚ), (498985930445067/16370000000000000 : ℚ)]
          pairSlope := ![(-43458620095053/172812500000000 : ℚ), (435145969341/3007812500000 : ℚ), (145192682165517/511562500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-65/648 : ℚ), (-65/648 : ℚ)]
          pairUpper := ![(-7/648 : ℚ), (3/8 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136632839/5000000000000 : ℚ),(273265679/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(32533691917/625000000000 : ℚ),(520539070673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13388710779/10000000000000 : ℚ),(669435539/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(24517839/5000000000000 : ℚ),(49035679/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-1174363498221/80000000000000 : ℚ), (-7/4 : ℚ), (-3149237711/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-2099687372013/16000000000000 : ℚ), (11/4 : ℚ), (-242467624377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1028066488101/395000000000000 : ℚ), (344003856773/22000000000000 : ℚ), (24065266481047/818500000000000 : ℚ)]
          pairSlope := ![(-83398489326459/345625000000000 : ℚ), (379514604933/2750000000000 : ℚ), (140798919370311/511562500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-65/648 : ℚ), (-65/648 : ℚ)]
          pairUpper := ![(-7/648 : ℚ), (3/8 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224945549/10000000000000 : ℚ),(4498911/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(477201675457/10000000000000 : ℚ),(238600837729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11021255653/10000000000000 : ℚ),(5510627827/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(39101043/10000000000000 : ℚ),(9775261/2500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/2 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-128348438271/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (3776729871969/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(628275501198403/27710000000000000 : ℚ), (7828533635567/737500000000000 : ℚ), (-10893378917024239/456130000000000000 : ℚ)]
            pairSlope := ![(-19140589618011/108242187500000 : ℚ), (3594894957199/46093750000000 : ℚ), (2607748750339173/7127031250000000 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (-101/952 : ℚ), (29/432 : ℚ)]
            pairUpper := ![(73/648 : ℚ), (9/32 : ℚ), (1945/3808 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(754990813/2000000000000 : ℚ),(1887477033/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69939442073/10000000000000 : ℚ),(34969721037/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(425156179/625000000000 : ℚ),(1360499773/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1720280331/625000000000 : ℚ),(27524485297/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(815025510353/5000000000000 : ℚ),(1630051020707/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-45671910897/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (1329701993081/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(598057269094257/27710000000000000 : ℚ), (36457259366387/3687500000000000 : ℚ), (-1320856866251103/57016250000000000 : ℚ)]
            pairSlope := ![(-18366301318887/108242187500000 : ℚ), (33864050535203/460937500000000 : ℚ), (5045247125600409/14254062500000000 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (-101/952 : ℚ), (29/432 : ℚ)]
            pairUpper := ![(73/648 : ℚ), (9/32 : ℚ), (1945/3808 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(815569837/2500000000000 : ℚ),(3262279349/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12088199937/2000000000000 : ℚ),(30220499843/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(5943115773/10000000000000 : ℚ),(2971557887/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12338904517/5000000000000 : ℚ),(4935561807/2000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(788101829533/5000000000000 : ℚ),(1576203659067/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-2834069356781/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (26506395041733/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(552683645009929/25205000000000000 : ℚ), (-28792570630263/6730000000000000 : ℚ), (-34928535800343179/411070000000000000 : ℚ)]
            pairSlope := ![(-2907935538021/196914062500000 : ℚ), (16837110174367/84125000000000 : ℚ), (6907645005933231/12845937500000000 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (41/1904 : ℚ), (151/864 : ℚ)]
            pairUpper := ![(37/162 : ℚ), (3/8 : ℚ), (547/952 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2083874527/250000000000 : ℚ),(83354981081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(490859167439/10000000000000 : ℚ),(6135739593/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(90084620431/10000000000000 : ℚ),(5630288777/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(185547076401/10000000000000 : ℚ),(92773538201/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1119994847709/5000000000000 : ℚ),(2239989695419/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-1067968210411/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (9882761616013/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1030133085527669/50410000000000000 : ℚ), (-13721593755083/3365000000000000 : ℚ), (-34273151252446307/411070000000000000 : ℚ)]
            pairSlope := ![(-5519576000871/393828125000000 : ℚ), (80161332991691/420625000000000 : ℚ), (3367577453098257/6422968750000000 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (41/1904 : ℚ), (151/864 : ℚ)]
            pairUpper := ![(37/162 : ℚ), (3/8 : ℚ), (547/952 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76283443599/10000000000000 : ℚ),(190708609/25000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(449216437091/10000000000000 : ℚ),(112304109273/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(20640196231/2500000000000 : ℚ),(3302431397/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(8617046877/500000000000 : ℚ),(172340937541/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1089390399651/5000000000000 : ℚ),(2178780799303/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-69341185277/200000000000000 : ℚ), (-17/10 : ℚ), (-253829021803/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (2563028193969/200000000000000 : ℚ), (27/10 : ℚ), (-1160409209031/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-140046813972539/4682000000000000 : ℚ), (747050041001581/409250000000000000 : ℚ), (-872419614260593/8952500000000000 : ℚ)]
            pairSlope := ![(-72421878118401/182890625000000 : ℚ), (-2130755430697929/25578125000000000 : ℚ), (69513349983777/111906250000000 : ℚ)]
            pairLower := ![(-1373/2592 : ℚ), (-79/324 : ℚ), (649/3808 : ℚ)]
            pairUpper := ![(-5/64 : ℚ), (41/1904 : ℚ), (41/64 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7465559463/10000000000000 : ℚ),(933194933/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(47463485073/10000000000000 : ℚ),(23731742537/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26861324283/2500000000000 : ℚ),(107445297133/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(224805002457/1250000000000 : ℚ),(1798440019657/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(84174189657/10000000000000 : ℚ),(42087094829/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-24394842329/80000000000000 : ℚ), (-7/4 : ℚ), (-91471150621/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (892154233267/80000000000000 : ℚ), (11/4 : ℚ), (-2068730128399/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-68082357076313/2341000000000000 : ℚ), (694887014269127/409250000000000000 : ℚ), (-3438567413122531/35810000000000000 : ℚ)]
            pairSlope := ![(-140387547989691/365781250000000 : ℚ), (-496476398590767/6394531250000000 : ℚ), (21283816398691/34970703125000 : ℚ)]
            pairLower := ![(-1373/2592 : ℚ), (-79/324 : ℚ), (649/3808 : ℚ)]
            pairUpper := ![(-5/64 : ℚ), (41/1904 : ℚ), (41/64 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3266826807/5000000000000 : ℚ),(1306730723/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(10138116287/2500000000000 : ℚ),(40552465149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47016593827/5000000000000 : ℚ),(18806637531/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(348439779927/2000000000000 : ℚ),(435549724909/2500000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(240772207/31250000000 : ℚ),(77047106241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-2419621438681/200000000000000 : ℚ), (-17/10 : ℚ), (-182371729729/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (959794742259/8000000000000 : ℚ), (27/10 : ℚ), (4711688624943/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(205347751170381/21550000000000000 : ℚ), (342843906479451/96185000000000000 : ℚ), (-1475497682992681/8022500000000000 : ℚ)]
            pairSlope := ![(-24157577199987/168359375000000 : ℚ), (372166627939407/24046250000000000 : ℚ), (199661914506341/250703125000000 : ℚ)]
            pairLower := ![(-1831/5184 : ℚ), (-65/648 : ℚ), (2027/7616 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (71/476 : ℚ), (11/16 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7116533643/1000000000000 : ℚ),(71165336431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2681937201/5000000000000 : ℚ),(5363874403/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(27771838607/625000000000 : ℚ),(444349417713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43626746527/5000000000000 : ℚ),(17450698611/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30104613317/500000000000 : ℚ),(602092266341/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(280441573997/10000000000000 : ℚ),(140220786999/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-181825057139/16000000000000 : ℚ), (-7/4 : ℚ), (-13063857077/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (8920197924979/80000000000000 : ℚ), (11/4 : ℚ), (13357656741/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(7765075533243/862000000000000 : ℚ), (123865502598709/38474000000000000 : ℚ), (-5859233271109251/32090000000000000 : ℚ)]
            pairSlope := ![(-9180221369571/67343750000000 : ℚ), (341855557934121/24046250000000000 : ℚ), (39343011385069/50140625000000 : ℚ)]
            pairLower := ![(-1831/5184 : ℚ), (-65/648 : ℚ), (2027/7616 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (71/476 : ℚ), (11/16 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(12987504081/2000000000000 : ℚ),(32468760203/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116641581/250000000000 : ℚ),(4665663241/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(101365885511/2500000000000 : ℚ),(81092708409/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75895776937/10000000000000 : ℚ),(37947888469/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(114312628791/2000000000000 : ℚ),(142890785989/2500000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(26248152259/1000000000000 : ℚ),(262481522591/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1Data) reserveBounds (by decide +kernel)

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,0] : Fin 4 → ℝ) i) ((![1,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesThirdPart000
end

section
namespace HlawkaHalfEta19FacesThirdPart002
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 0 (1/2 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-1603169640833/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (18516580218153/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(59511611499791/5065000000000000 : ℚ), (-6294947493167/121700000000000 : ℚ), (-932541231547449/75185000000000000 : ℚ)]
            pairSlope := ![(-15110786224269/316562500000000 : ℚ), (18357241601573/47539062500000 : ℚ), (685685429059491/2349531250000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (71/476 : ℚ), (7/162 : ℚ)]
            pairUpper := ![(365/2592 : ℚ), (15/32 : ℚ), (205/448 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23576024129/5000000000000 : ℚ),(47152048259/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(342899633669/10000000000000 : ℚ),(34289963367/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3142362323/625000000000 : ℚ),(50277797169/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(121139223929/1000000000000 : ℚ),(1211392239291/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-597785361359/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (6831347520107/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(110192574990061/10130000000000000 : ℚ), (-611709380048161/12170000000000000 : ℚ), (-898632153754843/75185000000000000 : ℚ)]
            pairSlope := ![(-14206364428689/316562500000000 : ℚ), (17721603407879/47539062500000 : ℚ), (659525304746763/2349531250000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (71/476 : ℚ), (7/162 : ℚ)]
            pairUpper := ![(365/2592 : ℚ), (15/32 : ℚ), (205/448 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42698954381/10000000000000 : ℚ),(21349477191/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19407237273/625000000000 : ℚ),(310515796369/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(45583653951/10000000000000 : ℚ),(712244593/156250000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(582476735103/5000000000000 : ℚ),(1164953470207/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-10659882346199/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (61038379770723/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(15709838816763/2300000000000000 : ℚ), (-22964338177637/160000000000000 : ℚ), (-7009865712567567/80765000000000000 : ℚ)]
            pairSlope := ![(14419796718753/143750000000000 : ℚ), (6311770190621/10000000000000 : ℚ), (2637456892324011/5047812500000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (31/112 : ℚ), (121/648 : ℚ)]
            pairUpper := ![(379/1296 : ℚ), (9/16 : ℚ), (301/544 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(313525951357/10000000000000 : ℚ),(156762975679/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282585091531/2500000000000 : ℚ),(9042722929/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1412707977/39062500000 : ℚ),(361653242113/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(252884681029/1250000000000 : ℚ),(2023077448233/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-4116752357491/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (4664607717957/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(29397889325397/4600000000000000 : ℚ), (-22645487298241/160000000000000 : ℚ), (-3436430117317721/40382500000000000 : ℚ)]
            pairSlope := ![(27151795574937/287500000000000 : ℚ), (6169709927577/10000000000000 : ℚ), (1284082575405381/2523906250000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (31/112 : ℚ), (121/648 : ℚ)]
            pairUpper := ![(379/1296 : ℚ), (9/16 : ℚ), (301/544 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(294053739819/10000000000000 : ℚ),(14702686991/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1060138117717/10000000000000 : ℚ),(530069058859/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(340090165277/10000000000000 : ℚ),(170045082639/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1964087757933/10000000000000 : ℚ),(982043878967/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-11541146989249/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (64168672354659/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(75669907810453/5675000000000000 : ℚ), (-6294947493167/121700000000000 : ℚ), (-3813468901699633/21530000000000000 : ℚ)]
            pairSlope := ![(44105031375147/354687500000000 : ℚ), (18357241601573/47539062500000 : ℚ), (3909331018089/5256347656250 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (71/476 : ℚ), (61/216 : ℚ)]
            pairUpper := ![(223/648 : ℚ), (15/32 : ℚ), (143/224 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169722749841/5000000000000 : ℚ),(339445499683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297077186827/2500000000000 : ℚ),(1188308747309/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(164564225723/5000000000000 : ℚ),(329128451447/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(112253685869/2000000000000 : ℚ),(280634214673/5000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1488358856187/5000000000000 : ℚ),(23813741699/80000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-4463649951177/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (24555230370561/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(142587107780863/11350000000000000 : ℚ), (-611709380048161/12170000000000000 : ℚ), (-1889250072904811/10765000000000000 : ℚ)]
            pairSlope := ![(41895311276421/354687500000000 : ℚ), (17721603407879/47539062500000 : ℚ), (491721090634683/672812500000000 : ℚ)]
            pairLower := ![(-3/32 : ℚ), (71/476 : ℚ), (61/216 : ℚ)]
            pairUpper := ![(223/648 : ℚ), (15/32 : ℚ), (143/224 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39854017421/1250000000000 : ℚ),(318832139369/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44645873401/400000000000 : ℚ),(558073417513/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(308964961517/10000000000000 : ℚ),(154482480759/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5321169673/100000000000 : ℚ),(532116967301/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(727665963441/2500000000000 : ℚ),(582132770753/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-28934287228933/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (22891719473433/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-429159158126007/20195000000000000 : ℚ), (-22964338177637/160000000000000 : ℚ), (-557538632125751/1834000000000000 : ℚ)]
            pairSlope := ![(98828248535451/315546875000000 : ℚ), (6311770190621/10000000000000 : ℚ), (281171494114209/286562500000000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (31/112 : ℚ), (337/864 : ℚ)]
            pairUpper := ![(149/324 : ℚ), (9/16 : ℚ), (191/272 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212752111977/2500000000000 : ℚ),(851008447909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2119603654947/10000000000000 : ℚ),(529900913737/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(787070486671/10000000000000 : ℚ),(49191905417/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(49112426117/400000000000 : ℚ),(613905326463/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1924970396463/5000000000000 : ℚ),(3849940792927/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-11382715142649/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (44551394368349/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-828789240169167/40390000000000000 : ℚ), (-22645487298241/160000000000000 : ℚ), (-1740662855936239/5731250000000000 : ℚ)]
            pairSlope := ![(47558596227381/157773437500000 : ℚ), (6169709927577/10000000000000 : ℚ), (43484618950821/44775390625000 : ℚ)]
            pairLower := ![(9/128 : ℚ), (31/112 : ℚ), (337/864 : ℚ)]
            pairUpper := ![(149/324 : ℚ), (9/16 : ℚ), (191/272 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50815692601/625000000000 : ℚ),(813051081617/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2025063380379/10000000000000 : ℚ),(101253169019/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(750878095911/10000000000000 : ℚ),(93859761989/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(118103688167/1000000000000 : ℚ),(1181036881671/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(3782485517319/10000000000000 : ℚ),(94562137933/250000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-802810411443/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (2395913521977/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1189079317311/205000000000000 : ℚ), (-58500883795587/10595000000000000 : ℚ), (-1305610147006469/17227500000000000 : ℚ)]
            pairSlope := ![(-229121894363/3203125000000 : ℚ), (87790364751033/662187500000000 : ℚ), (58946355331367/107671875000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/162 : ℚ), (71/476 : ℚ)]
            pairUpper := ![(9/128 : ℚ), (31/112 : ℚ), (77/128 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23612070923/10000000000000 : ℚ),(5903017731/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221843844627/10000000000000 : ℚ),(55460961157/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-2364320983/640000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (4363393684661/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2204755584297/410000000000000 : ℚ), (-4236763294877/815000000000000 : ℚ), (-1025347690740559/13782000000000000 : ℚ)]
            pairSlope := ![(-53555078513/800781250000 : ℚ), (6336772414119/50937500000000 : ℚ), (143897762512259/269179687500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (7/162 : ℚ), (71/476 : ℚ)]
            pairUpper := ![(9/128 : ℚ), (31/112 : ℚ), (77/128 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(844400351/400000000000 : ℚ),(2638751097/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7933443063/400000000000 : ℚ),(6198002393/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-794429596837/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (32784138831753/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(44310276518701/3938000000000000 : ℚ), (-58500883795587/10595000000000000 : ℚ), (-8379196165606113/28370000000000000 : ℚ)]
            pairSlope := ![(858612953439/76914062500000 : ℚ), (87790364751033/662187500000000 : ℚ), (440545423991001/443281250000000 : ℚ)]
            pairLower := ![(-229/1296 : ℚ), (7/162 : ℚ), (689/1904 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (31/112 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58413940943/5000000000000 : ℚ),(116827881887/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607113682069/10000000000000 : ℚ),(60711368207/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(144991427/15625000000 : ℚ),(92794513281/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(321411309751/5000000000000 : ℚ),(642822619503/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-1506219836111/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (12300040043291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(203953126279629/19690000000000000 : ℚ), (-4236763294877/815000000000000 : ℚ), (-8373928407500279/28370000000000000 : ℚ)]
            pairSlope := ![(3219561841941/307656250000000 : ℚ), (6336772414119/50937500000000 : ℚ), (436415911684767/443281250000000 : ℚ)]
            pairLower := ![(-229/1296 : ℚ), (7/162 : ℚ), (689/1904 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (31/112 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107587131149/10000000000000 : ℚ),(2151742623/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13977318231/250000000000 : ℚ),(559092729241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10636379767/1250000000000 : ℚ),(85091038137/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(76371052727/1250000000000 : ℚ),(610968421817/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-8169122808933/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (51621699914793/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(879963463469/190000000000000 : ℚ), (-3708017311447/68125000000000 : ℚ), (-82477088470709/442500000000000 : ℚ)]
            pairSlope := ![(24168586513/371093750000 : ℚ), (261663100481601/749375000000000 : ℚ), (10869355763287/13828125000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (121/648 : ℚ), (31/112 : ℚ)]
            pairUpper := ![(15/64 : ℚ), (55/136 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60067079477/2500000000000 : ℚ),(240268317909/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(955957405829/10000000000000 : ℚ),(95595740583/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-3139333409489/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (3925582571427/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(813385850771/190000000000000 : ℚ), (-114985437666211/2180000000000000 : ℚ), (-81850713328757/442500000000000 : ℚ)]
            pairSlope := ![(180153103313/2968750000000 : ℚ), (201140740634013/599500000000000 : ℚ), (334429807061/432128906250 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (121/648 : ℚ), (31/112 : ℚ)]
            pairUpper := ![(15/64 : ℚ), (55/136 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56059525169/2500000000000 : ℚ),(224238100677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446088928571/5000000000000 : ℚ),(892177857143/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-16133770855167/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (79236616888071/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(22382912293/713200000000000 : ℚ), (-3708017311447/68125000000000 : ℚ), (-125733972437573/290000000000000 : ℚ)]
            pairSlope := ![(2266263117891/13929687500000 : ℚ), (261663100481601/749375000000000 : ℚ), (6866161168531/5664062500000 : ℚ)]
            pairLower := ![(-1/5184 : ℚ), (121/648 : ℚ), (205/448 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (55/136 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(474522672209/10000000000000 : ℚ),(47452267221/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(733672378593/5000000000000 : ℚ),(1467344757187/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(467/5000000000000 : ℚ),(187/2000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(121139223929/1000000000000 : ℚ),(1211392239291/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-6278721837931/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (30509921176119/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(265239583983/8915000000000000 : ℚ), (-114985437666211/2180000000000000 : ℚ), (-31600516862029/72500000000000 : ℚ)]
            pairSlope := ![(2685545281701/17412109375000 : ℚ), (201140740634013/599500000000000 : ℚ), (27348781136313/22656250000000 : ℚ)]
            pairLower := ![(-1/5184 : ℚ), (121/648 : ℚ), (205/448 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (55/136 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(448480131279/10000000000000 : ℚ),(5606001641/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(693407299457/5000000000000 : ℚ),(277362919783/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(609/10000000000000 : ℚ),(61/1000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(582476735103/5000000000000 : ℚ),(1164953470207/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/2 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-8989699296067/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (151042117942071/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-331624371058339/5210000000000000 : ℚ), (-52497776572499/578000000000000 : ℚ), (-2221464812383308587/4145950000000000000 : ℚ)]
          pairSlope := ![(77392558803411/162812500000000 : ℚ), (42407785627701/90312500000000 : ℚ), (87970562703040203/64780468750000000 : ℚ)]
          pairLower := ![(377/2592 : ℚ), (37/156 : ℚ), (169/324 : ℚ)]
          pairUpper := ![(473/864 : ℚ), (15/32 : ℚ), (14499/17984 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1322014602361/10000000000000 : ℚ),(661007301181/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1398538129093/5000000000000 : ℚ),(2797076258187/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54866486887/10000000000000 : ℚ),(6858310861/1250000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(862566484203/5000000000000 : ℚ),(1725132968407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1965793864749/10000000000000 : ℚ),(7863175459/40000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(5590102113129/10000000000000 : ℚ),(559010211313/1000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-17827518062281/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (11854509272177/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-324205688177677/5210000000000000 : ℚ), (-128303030627821/1445000000000000 : ℚ), (-2240834458764742247/4145950000000000000 : ℚ)]
          pairSlope := ![(15046844642343/32562500000000 : ℚ), (41089606787151/90312500000000 : ℚ), (87864790914160533/64780468750000000 : ℚ)]
          pairLower := ![(377/2592 : ℚ), (37/156 : ℚ), (169/324 : ℚ)]
          pairUpper := ![(473/864 : ℚ), (15/32 : ℚ), (14499/17984 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159174268413/1250000000000 : ℚ),(254678829461/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2694206652767/10000000000000 : ℚ),(84193957899/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(49824445117/10000000000000 : ℚ),(24912222559/5000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(834948452177/5000000000000 : ℚ),(333979380871/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1907459586147/10000000000000 : ℚ),(476864896537/2500000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(5530218986607/10000000000000 : ℚ),(345638686663/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-70424814323417/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (200392969891977/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6089356454836861/36670000000000000 : ℚ), (-638231745263257/3290000000000000 : ℚ), (-1207122806457292853/1799390000000000000 : ℚ)]
          pairSlope := ![(205502156396901/286484375000000 : ℚ), (29646655830831/41125000000000 : ℚ), (8672785182569673/5623093750000000 : ℚ)]
          pairLower := ![(2837/10368 : ℚ), (1097/3120 : ℚ), (769/1296 : ℚ)]
          pairUpper := ![(271/432 : ℚ), (9/16 : ℚ), (7557/8992 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1035659034167/5000000000000 : ℚ),(414263613667/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148439236957/400000000000 : ℚ),(1855490461963/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(302234291347/10000000000000 : ℚ),(75558572837/2500000000000 : ℚ)⟩, ⟨(594758271463/10000000000000 : ℚ),(74344783933/1250000000000 : ℚ)⟩, ⟨(610812086333/2500000000000 : ℚ),(2443248345333/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(354912243821/1250000000000 : ℚ),(2839297950569/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(3126809617631/5000000000000 : ℚ),(6253619235263/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-28165193084263/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (79295639564977/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6027059750939469/36670000000000000 : ℚ), (-1263815479534819/6580000000000000 : ℚ), (-1222255223782637829/1799390000000000000 : ℚ)]
          pairSlope := ![(100869041947203/143242187500000 : ℚ), (58135193363091/82250000000000 : ℚ), (43464188726796159/28115468750000000 : ℚ)]
          pairLower := ![(2837/10368 : ℚ), (1097/3120 : ℚ), (769/1296 : ℚ)]
          pairUpper := ![(271/432 : ℚ), (9/16 : ℚ), (7557/8992 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2011799506017/10000000000000 : ℚ),(1005899753009/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3604347252953/10000000000000 : ℚ),(1802173626477/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(141635447589/5000000000000 : ℚ),(283270895179/10000000000000 : ℚ)⟩, ⟨(141118223613/2500000000000 : ℚ),(564472894453/10000000000000 : ℚ)⟩, ⟨(595077717991/2500000000000 : ℚ),(476062174393/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(173366532719/625000000000 : ℚ),(554772904701/2000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(3099745907701/5000000000000 : ℚ),(6199491815403/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-5535930227199/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (111308076787851/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-18342294424533/1048400000000000 : ℚ), (-6317736106599057/187907500000000000 : ℚ), (-200395320896096807/346390000000000000 : ℚ)]
          pairSlope := ![(29578639478247/102382812500000 : ℚ), (124385399042541/469768750000000 : ℚ), (3839162696033749/2706171875000000 : ℚ)]
          pairLower := ![(1/16 : ℚ), (71/476 : ℚ), (1223/2248 : ℚ)]
          pairUpper := ![(3053/6912 : ℚ), (1097/3120 : ℚ), (367/448 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(814107386351/10000000000000 : ℚ),(50881711647/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257657585157/1250000000000 : ℚ),(2061260681257/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(966432240467/5000000000000 : ℚ),(386572896187/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1101114044547/10000000000000 : ℚ),(275278511137/2500000000000 : ℚ)⟩, ⟨(594758271463/10000000000000 : ℚ),(74344783933/1250000000000 : ℚ)⟩, ⟨(1459109027207/2500000000000 : ℚ),(5836436108829/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-10880207288409/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (43289546756203/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-441730934613039/26210000000000000 : ℚ), (-24289511379064243/751630000000000000 : ℚ), (-202404798273416201/346390000000000000 : ℚ)]
          pairSlope := ![(5681609827227/20476562500000 : ℚ), (1185944628189867/4697687500000000 : ℚ), (1535678657920981/1082468750000000 : ℚ)]
          pairLower := ![(1/16 : ℚ), (71/476 : ℚ), (1223/2248 : ℚ)]
          pairUpper := ![(3053/6912 : ℚ), (1097/3120 : ℚ), (367/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24286176983/312500000000 : ℚ),(777157663457/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122981666921/625000000000 : ℚ),(1967706670737/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(11718254617/62500000000 : ℚ),(1874920738721/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(211406556101/2000000000000 : ℚ),(528516390253/5000000000000 : ℚ)⟩, ⟨(141118223613/2500000000000 : ℚ),(564472894453/10000000000000 : ℚ)⟩, ⟨(1155705376987/2000000000000 : ℚ),(722315860617/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-50388931253091/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (162308130333633/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1078896036346501/11650000000000000 : ℚ), (-4520269200870927/41330000000000000 : ℚ), (-259565889937267169/364840000000000000 : ℚ)]
          pairSlope := ![(47553784213131/91015625000000 : ℚ), (262327344682767/516625000000000 : ℚ), (18198559336997863/11401250000000000 : ℚ)]
          pairLower := ![(13/64 : ℚ), (31/112 : ℚ), (5507/8992 : ℚ)]
          pairUpper := ![(1867/3456 : ℚ), (727/1560 : ℚ), (463/544 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(296405477959/2000000000000 : ℚ),(370506847449/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3005706117289/10000000000000 : ℚ),(300570611729/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(1330542360131/5000000000000 : ℚ),(2661084720263/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1896446420109/10000000000000 : ℚ),(189644642011/1000000000000 : ℚ)⟩, ⟨(636321354497/5000000000000 : ℚ),(254528541799/2000000000000 : ℚ)⟩, ⟨(6470705682581/10000000000000 : ℚ),(3235352841291/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-20027638855417/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (63828506371707/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-52893329838213/582500000000000 : ℚ), (-885897258498373/8266000000000000 : ℚ), (-263086783744784691/364840000000000000 : ℚ)]
          pairSlope := ![(9256182307461/18203125000000 : ℚ), (254607909993801/516625000000000 : ℚ), (18258242891482913/11401250000000000 : ℚ)]
          pairLower := ![(13/64 : ℚ), (31/112 : ℚ), (5507/8992 : ℚ)]
          pairUpper := ![(1867/3456 : ℚ), (727/1560 : ℚ), (463/544 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89409102033/625000000000 : ℚ),(1430545632529/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(362661968021/1250000000000 : ℚ),(2901295744169/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(2596639385929/10000000000000 : ℚ),(259663938593/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(229868318739/1250000000000 : ℚ),(1838946549913/10000000000000 : ℚ)⟩, ⟨(306243580009/2500000000000 : ℚ),(1224974320037/10000000000000 : ℚ)⟩, ⟨(3209377144449/5000000000000 : ℚ),(6418754288899/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (1/4 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-37324709065077/40000000000000 : ℚ), (-17/10 : ℚ), (-775261590503/1600000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (370141160771529/200000000000000 : ℚ), (27/10 : ℚ), (9800080585551/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-251540203113743/953500000000000 : ℚ), (-48184288510637/406000000000000 : ℚ), (-2446352657111022719/2322050000000000000 : ℚ)]
          pairSlope := ![(138712220034111/148984375000000 : ℚ), (74476295618439/126875000000000 : ℚ), (18259444411052949/9070507812500000 : ℚ)]
          pairLower := ![(593/1728 : ℚ), (37/156 : ℚ), (493/648 : ℚ)]
          pairUpper := ![(1843/2592 : ℚ), (9/16 : ℚ), (16549/17984 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2850226435671/10000000000000 : ℚ),(356278304459/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(6854465940213/10000000000000 : ℚ),(3427232970107/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2268537172581/5000000000000 : ℚ),(4537074345163/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(557031274233/10000000000000 : ℚ),(278515637117/5000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(1195017251449/2500000000000 : ℚ),(4780069005797/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(796404872299/2000000000000 : ℚ),(497753045187/1250000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(998621151779/1250000000000 : ℚ),(7988969214233/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-75996090100837/80000000000000 : ℚ), (-7/4 : ℚ), (-38986349600447/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (29826479404029/16000000000000 : ℚ), (11/4 : ℚ), (97522258385651/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5017947371852359/19070000000000000 : ℚ), (-118525189748779/1015000000000000 : ℚ), (-19504728340114409/18141015625000000 : ℚ)]
          pairSlope := ![(137160285355683/148984375000000 : ℚ), (18173319771009/31718750000000 : ℚ), (73760364220023153/36282031250000000 : ℚ)]
          pairLower := ![(593/1728 : ℚ), (37/156 : ℚ), (493/648 : ℚ)]
          pairUpper := ![(1843/2592 : ℚ), (9/16 : ℚ), (16549/17984 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2784739257173/10000000000000 : ℚ),(1392369628587/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(6778745319097/10000000000000 : ℚ),(3389372659549/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221641496331/500000000000 : ℚ),(4432829926621/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(66003222513/1250000000000 : ℚ),(105605156021/2000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(4715174413703/10000000000000 : ℚ),(589396801713/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(391469949259/1000000000000 : ℚ),(3914699492591/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(497238832461/625000000000 : ℚ),(7955821319377/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-131506468214817/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (296928246572361/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5185270445320397/12190000000000000 : ℚ), (-48184288510637/406000000000000 : ℚ), (-34711559770363/24218750000000 : ℚ)]
          pairSlope := ![(14427075768687/11904296875000 : ℚ), (74476295618439/126875000000000 : ℚ), (58930309770363/24218750000000 : ℚ)]
          pairLower := ![(4583/10368 : ℚ), (37/156 : ℚ), (1141/1296 : ℚ)]
          pairUpper := ![(515/648 : ℚ), (9/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1933918650217/5000000000000 : ℚ),(773567460087/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5498671232821/10000000000000 : ℚ),(2749335616411/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(137923464781/1250000000000 : ℚ),(1103387718249/10000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(7089861245907/10000000000000 : ℚ),(1772465311477/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-53205527726789/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (118861431638477/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7818984411942721/18285000000000000 : ℚ), (-118525189748779/1015000000000000 : ℚ), (-142492127072869/96875000000000 : ℚ)]
          pairSlope := ![(28737455046057/23808593750000 : ℚ), (18173319771009/31718750000000 : ℚ), (239367127072869/96875000000000 : ℚ)]
          pairLower := ![(4583/10368 : ℚ), (37/156 : ℚ), (1141/1296 : ℚ)]
          pairUpper := ![(515/648 : ℚ), (9/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1900197418813/5000000000000 : ℚ),(3800394837627/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5402792347203/10000000000000 : ℚ),(1350698086801/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1059255893409/10000000000000 : ℚ),(105925589341/1000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(140897005661/200000000000 : ℚ),(7044850283051/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 0 (3/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-69270589117331/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (198318732101271/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1402163255915819/8522500000000000 : ℚ), (-12373613246916039/274926250000000000 : ℚ), (-386016424332159/320312500000000 : ℚ)]
            pairSlope := ![(186725436623757/266328125000000 : ℚ), (127652472131613/429572265625000 : ℚ), (706328924332159/320312500000000 : ℚ)]
            pairLower := ![(971/3456 : ℚ), (327/1732 : ℚ), (3471/4496 : ℚ)]
            pairUpper := ![(3161/5184 : ℚ), (1097/3120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(407474053631/2000000000000 : ℚ),(509342567039/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1836284556493/5000000000000 : ℚ),(3672569112987/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10143617427/312500000000 : ℚ),(64919151533/2000000000000 : ℚ)⟩, ⟨(110968479527/10000000000000 : ℚ),(13871059941/1250000000000 : ℚ)⟩, ⟨(4972747869521/10000000000000 : ℚ),(2486373934761/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2629848061661/10000000000000 : ℚ),(1314924030831/5000000000000 : ℚ)⟩, ⟨(594758271463/10000000000000 : ℚ),(74344783933/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-27695103922091/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (78450850742253/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5547705704087293/34090000000000000 : ℚ), (-11934971293802637/274926250000000000 : ℚ), (-789994203702987/640625000000000 : ℚ)]
            pairSlope := ![(183138281027883/266328125000000 : ℚ), (7808194736502303/27492625000000000 : ℚ), (1430619203702987/640625000000000 : ℚ)]
            pairLower := ![(971/3456 : ℚ), (327/1732 : ℚ), (3471/4496 : ℚ)]
            pairUpper := ![(3161/5184 : ℚ), (1097/3120 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1978221708719/10000000000000 : ℚ),(24727771359/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3565947761011/10000000000000 : ℚ),(891486940253/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(304631714173/10000000000000 : ℚ),(152315857087/5000000000000 : ℚ)⟩, ⟨(102093861083/10000000000000 : ℚ),(25523465271/2500000000000 : ℚ)⟩, ⟨(1227207114143/2500000000000 : ℚ),(4908828456573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(320699768327/1250000000000 : ℚ),(2565598146617/10000000000000 : ℚ)⟩, ⟨(141118223613/2500000000000 : ℚ),(564472894453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-52429246076669/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (33283126789227/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52455067785773/519218750000000 : ℚ), (-4655248353740467/166246250000000000 : ℚ), (-1398574610218561/1146875000000000 : ℚ)]
            pairSlope := ![(17437026865329/32451171875000 : ℚ), (18877790634255539/83123125000000000 : ℚ), (2545449610218561/1146875000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (71/476 : ℚ), (6469/8304 : ℚ)]
            pairUpper := ![(5591/10368 : ℚ), (2151/6928 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48188645291/312500000000 : ℚ),(1542036649313/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1540885499501/5000000000000 : ℚ),(3081770999003/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(127386820317/250000000000 : ℚ),(5095472812681/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1887318339559/10000000000000 : ℚ),(47182958489/250000000000 : ℚ)⟩, ⟨(425096799/10000000000 : ℚ),(425096799001/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-20853907742889/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (65491925832663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3294535625501507/33230000000000000 : ℚ), (-35636790332016657/1329970000000000000 : ℚ), (-1431388628865187/1146875000000000 : ℚ)]
            pairSlope := ![(135826738905339/259609375000000 : ℚ), (3581634468469519/16624625000000000 : ℚ), (2578263628865187/1146875000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (71/476 : ℚ), (6469/8304 : ℚ)]
            pairUpper := ![(5591/10368 : ℚ), (2151/6928 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186195604847/1250000000000 : ℚ),(1489564838777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488452859833/5000000000000 : ℚ),(2976905719667/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(2516123671613/5000000000000 : ℚ),(5032247343227/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1829931720013/10000000000000 : ℚ),(914965860007/5000000000000 : ℚ)⟩, ⟨(400949301563/10000000000000 : ℚ),(100237325391/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-87220378099337/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (229282124624901/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-387629524047899/1615000000000000 : ℚ), (-4520269200870927/41330000000000000 : ℚ), (-69465005621047/54453125000000 : ℚ)]
          pairSlope := ![(2747449683819/3154296875000 : ℚ), (262327344682767/516625000000000 : ℚ), (123918130621047/54453125000000 : ℚ)]
          pairLower := ![(43/128 : ℚ), (31/112 : ℚ), (14499/17984 : ℚ)]
          pairUpper := ![(1759/2592 : ℚ), (727/1560 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1282652619107/5000000000000 : ℚ),(513061047643/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4245965270831/10000000000000 : ℚ),(265372829427/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(5590102113129/10000000000000 : ℚ),(559010211313/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3510777239117/10000000000000 : ℚ),(1755388619559/5000000000000 : ℚ)⟩, ⟨(636321354497/5000000000000 : ℚ),(254528541799/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-35020731575253/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (91087178350839/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2122377520193143/8882500000000000 : ℚ), (-885897258498373/8266000000000000 : ℚ), (-44467325922697/34033203125000 : ℚ)]
          pairSlope := ![(238577411250657/277578125000000 : ℚ), (254607909993801/516625000000000 : ℚ), (78500529047697/34033203125000 : ℚ)]
          pairLower := ![(43/128 : ℚ), (31/112 : ℚ), (14499/17984 : ℚ)]
          pairUpper := ![(1759/2592 : ℚ), (727/1560 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250740413401/5000000000000 : ℚ),(2501480826803/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2070163144337/5000000000000 : ℚ),(165613051547/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(5530218986607/10000000000000 : ℚ),(345638686663/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(3443378918239/10000000000000 : ℚ),(21521118239/62500000000 : ℚ)⟩, ⟨(306243580009/2500000000000 : ℚ),(1224974320037/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-15322834719423/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (76705102768671/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(56222973733843/18475000000000000 : ℚ), (-740762829874629/59390000000000000 : ℚ), (-2505958616122119923/3910630000000000000 : ℚ)]
          pairSlope := ![(10643785016247/72167968750000 : ℚ), (585328032080841/3711875000000000 : ℚ), (2299190751025077/1527589843750000 : ℚ)]
          pairLower := ![(-53/2592 : ℚ), (99/1124 : ℚ), (547/952 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (31/112 : ℚ), (10457/12480 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(450671609393/10000000000000 : ℚ),(225335804697/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(710232433043/5000000000000 : ℚ),(1420464866087/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(274618857/10000000000000 : ℚ),(137309429/5000000000000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(1119994847709/5000000000000 : ℚ),(2239989695419/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(3101628763697/5000000000000 : ℚ),(1240651505479/2000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-5957440601081/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (29506973206073/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21271787664791/7390000000000000 : ℚ), (-701120211733559/59390000000000000 : ℚ), (-2535524183130471311/3910630000000000000 : ℚ)]
          pairSlope := ![(4031796863601/28867187500000 : ℚ), (550370454275523/3711875000000000 : ℚ), (1842414094711827/1222071875000000 : ℚ)]
          pairLower := ![(-53/2592 : ℚ), (99/1124 : ℚ), (547/952 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (31/112 : ℚ), (10457/12480 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26595716969/625000000000 : ℚ),(85106294301/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1341226054821/10000000000000 : ℚ),(670613027411/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56520033/2500000000000 : ℚ),(226080133/10000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(1089390399651/5000000000000 : ℚ),(2178780799303/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(1537161314193/2500000000000 : ℚ),(6148645256773/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-34382037452229/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (127590849468909/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-355315847814721/8307500000000000 : ℚ), (-4707939225015367/68615000000000000 : ℚ), (-15344616411613687/19928000000000000 : ℚ)]
          pairSlope := ![(46047937179357/129804687500000 : ℚ), (329565446049379/857687500000000 : ℚ), (1041512841131763/622750000000000 : ℚ)]
          pairLower := ![(1375/10368 : ℚ), (1011/4496 : ℚ), (143/224 : ℚ)]
          pairUpper := ![(29/64 : ℚ), (55/136 : ℚ), (5407/6240 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252809098913/2500000000000 : ℚ),(1011236395653/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2362793508683/10000000000000 : ℚ),(590698377171/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42760307141/10000000000000 : ℚ),(21380153571/5000000000000 : ℚ)⟩, ⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(1488358856187/5000000000000 : ℚ),(23813741699/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩, ⟨(1358356612901/2000000000000 : ℚ),(3395891532253/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-13569132204891/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (49821843824027/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-688807398775853/16615000000000000 : ℚ), (-9151157909744851/137230000000000000 : ℚ), (-1946779170574949/2491000000000000 : ℚ)]
          pairSlope := ![(44360170344567/129804687500000 : ℚ), (3173289535777331/8576875000000000 : ℚ), (261577325256429/155687500000000 : ℚ)]
          pairLower := ![(1375/10368 : ℚ), (1011/4496 : ℚ), (143/224 : ℚ)]
          pairUpper := ![(29/64 : ℚ), (55/136 : ℚ), (5407/6240 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(969223728919/10000000000000 : ℚ),(24230593223/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283078658091/1250000000000 : ℚ),(2264629264729/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38651931527/10000000000000 : ℚ),(4831491441/1250000000000 : ℚ)⟩, ⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(727665963441/2500000000000 : ℚ),(582132770753/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩, ⟨(842912332007/1250000000000 : ℚ),(6743298656057/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-7685928539349/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (136852429514391/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2955143798977/53950000000000 : ℚ), (-1623355947469701/93410000000000000 : ℚ), (-26081772491923/21093750000000 : ℚ)]
            pairSlope := ![(33099874126677/84296875000000 : ℚ), (1024097362023729/5838125000000000 : ℚ), (47175522491923/21093750000000 : ℚ)]
            pairLower := ![(541/3456 : ℚ), (241/2076 : ℚ), (1499/1904 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (31/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(565141804363/5000000000000 : ℚ),(1130283608727/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1267152125133/5000000000000 : ℚ),(2534304250267/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16727211307/2500000000000 : ℚ),(66908845229/10000000000000 : ℚ)⟩, ⟨(14924582001/5000000000000 : ℚ),(29849164003/10000000000000 : ℚ)⟩, ⟨(1048560890919/2000000000000 : ℚ),(1310701113649/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-3039568217509/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (10709713729539/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-574625845762567/10790000000000000 : ℚ), (-61660785949397/3736400000000000 : ℚ), (-3559970248921/2812500000000 : ℚ)]
            pairSlope := ![(15981090403131/42148437500000 : ℚ), (38588612590857/233525000000000 : ℚ), (6372470248921/2812500000000 : ℚ)]
            pairLower := ![(541/3456 : ℚ), (241/2076 : ℚ), (1499/1904 : ℚ)]
            pairUpper := ![(15/32 : ℚ), (31/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13569500971/125000000000 : ℚ),(1085560077681/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1217012923811/5000000000000 : ℚ),(2434025847623/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(609838321/100000000000 : ℚ),(60983832101/10000000000000 : ℚ)⟩, ⟨(13401137437/5000000000000 : ℚ),(214418199/80000000000 : ℚ)⟩, ⟨(5180484685689/10000000000000 : ℚ),(518048468569/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-4579814527947/40000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (98782784584641/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-758161546895313/40862000000000000 : ℚ), (-7952611367144727/749482000000000000 : ℚ), (-14719825289084724203/13158410000000000000 : ℚ)]
              pairSlope := ![(42850150916283/199521484375000 : ℚ), (31981773972885903/234213125000000000 : ℚ), (42836454209053713/20560015625000000 : ℚ)]
              pairLower := ![(163/1728 : ℚ), (99/1124 : ℚ), (5523/6928 : ℚ)]
              pairUpper := ![(28255/82944 : ℚ), (2065/8304 : ℚ), (22937/24960 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(673502136461/10000000000000 : ℚ),(336751068231/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1829310825641/10000000000000 : ℚ),(914655412821/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(4260675389/2500000000000 : ℚ),(17042701557/10000000000000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(1355724211459/2500000000000 : ℚ),(5422896845837/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(546056910399/10000000000000 : ℚ),(341285569/6250000000 : ℚ)⟩, ⟨(233457769469/10000000000000 : ℚ),(23345776947/1000000000000 : ℚ)⟩, ⟨(1591909909927/2000000000000 : ℚ),(1989887387409/2500000000000 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1793905588109/16000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (38283599034373/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-3620465969456661/204310000000000000 : ℚ), (-37478065516473629/3747410000000000000 : ℚ), (-7518760618671106343/6579205000000000000 : ℚ)]
              pairSlope := ![(20342628373851/99760742187500 : ℚ), (598591196702379/4684262500000000 : ℚ), (21650767087039233/10280007812500000 : ℚ)]
              pairLower := ![(163/1728 : ℚ), (99/1124 : ℚ), (5523/6928 : ℚ)]
              pairUpper := ![(28255/82944 : ℚ), (2065/8304 : ℚ), (22937/24960 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32034028359/500000000000 : ℚ),(640680567181/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1740163592471/10000000000000 : ℚ),(217520449059/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3786261809/2500000000000 : ℚ),(15145047237/10000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(5361788780193/10000000000000 : ℚ),(2680894390097/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(258716083789/5000000000000 : ℚ),(517432167579/10000000000000 : ℚ)⟩, ⟨(5444148667/250000000000 : ℚ),(217765946681/10000000000000 : ℚ)⟩, ⟨(7925982193711/10000000000000 : ℚ),(495373887107/625000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-6329858104003/40000000000000 : ℚ)]
              slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (121108114626921/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1055699862155239/25560000000000000 : ℚ), (-7952611367144727/749482000000000000 : ℚ), (-161666737645081/109765625000000 : ℚ)]
              pairSlope := ![(6939460292391/22187500000000 : ℚ), (31981773972885903/234213125000000000 : ℚ), (271432362645081/109765625000000 : ℚ)]
              pairLower := ![(1573/10368 : ℚ), (99/1124 : ℚ), (12451/13856 : ℚ)]
              pairUpper := ![(4129/10368 : ℚ), (2065/8304 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(930861485881/10000000000000 : ℚ),(465430742941/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2242742863461/10000000000000 : ℚ),(1121371431731/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(30744050611/5000000000000 : ℚ),(61488101223/10000000000000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(7492541684571/10000000000000 : ℚ),(1873135421143/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(832539244821/10000000000000 : ℚ),(416269622411/5000000000000 : ℚ)⟩, ⟨(233457769469/10000000000000 : ℚ),(23345776947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-12471490966309/80000000000000 : ℚ)]
              slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (47217984268411/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1019624562151927/25560000000000000 : ℚ), (-37478065516473629/3747410000000000000 : ℚ), (-331982062759823/219531250000000 : ℚ)]
              pairSlope := ![(6652143258543/22187500000000 : ℚ), (598591196702379/4684262500000000 : ℚ), (551513312759823/219531250000000 : ℚ)]
              pairLower := ![(1573/10368 : ℚ), (99/1124 : ℚ), (12451/13856 : ℚ)]
              pairUpper := ![(4129/10368 : ℚ), (2065/8304 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(445410391653/5000000000000 : ℚ),(890820783307/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10731360061/50000000000 : ℚ),(2146272012201/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3497218653/625000000000 : ℚ),(55955498449/10000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(7452594398337/10000000000000 : ℚ),(3726297199169/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(31803301087/400000000000 : ℚ),(99385315897/1250000000000 : ℚ)⟩, ⟨(5444148667/250000000000 : ℚ),(217765946681/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-63075020264451/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (186957621476163/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2850560281045109/19315000000000000 : ℚ), (-1713633503684311/21985000000000000 : ℚ), (-16488697238197/12656250000000 : ℚ)]
            pairSlope := ![(3010362478713/4715576171875 : ℚ), (1399220487553839/3435156250000000 : ℚ), (29144947238197/12656250000000 : ℚ)]
            pairLower := ![(3913/13824 : ℚ), (2065/8304 : ℚ), (367/448 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (55/136 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371029530967/2000000000000 : ℚ),(463786913709/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(865544543871/2500000000000 : ℚ),(692435635097/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(331181090217/10000000000000 : ℚ),(165590545109/5000000000000 : ℚ)⟩, ⟨(233457769469/10000000000000 : ℚ),(23345776947/1000000000000 : ℚ)⟩, ⟨(1459109027207/2500000000000 : ℚ),(5836436108829/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(867809118241/10000000000000 : ℚ),(433904559121/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-25174332888513/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (73828415644203/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-562390680182489/3863000000000000 : ℚ), (-133471366041343/1758800000000000 : ℚ), (-2111757725681/1582031250000 : ℚ)]
            pairSlope := ![(23546581645851/37724609375000 : ℚ), (1349117571820929/3435156250000000 : ℚ), (3693788975681/1582031250000 : ℚ)]
            pairLower := ![(3913/13824 : ℚ), (2065/8304 : ℚ), (367/448 : ℚ)]
            pairUpper := ![(9/16 : ℚ), (55/136 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(449541658723/2500000000000 : ℚ),(1798166634893/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209739817171/625000000000 : ℚ),(3355837074737/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(62185529019/2000000000000 : ℚ),(38865955637/1250000000000 : ℚ)⟩, ⟨(5444148667/250000000000 : ℚ),(217765946681/10000000000000 : ℚ)⟩, ⟨(1155705376987/2000000000000 : ℚ),(722315860617/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(207350652693/2500000000000 : ℚ),(829402610773/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-49619988740761/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (32148839331567/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5540592946560613/56870000000000000 : ℚ), (-3594894255655261/57021406250000000 : ℚ), (-492820474923271/373203125000000 : ℚ)]
            pairSlope := ![(7019624002887/13884277343750 : ℚ), (20498177819487807/57021406250000000 : ℚ), (866023599923271/373203125000000 : ℚ)]
            pairLower := ![(1591/6912 : ℚ), (1011/4496 : ℚ), (22935/27712 : ℚ)]
            pairUpper := ![(2615/5184 : ℚ), (1583/4152 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29188228671/200000000000 : ℚ),(1459411433551/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(372093047819/1250000000000 : ℚ),(2976744382553/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47371749507/2500000000000 : ℚ),(189486998029/10000000000000 : ℚ)⟩, ⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(239995639737/400000000000 : ℚ),(2999945496713/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(78803969683/500000000000 : ℚ),(1576079393661/10000000000000 : ℚ)⟩, ⟨(740122554423/10000000000000 : ℚ),(92515319303/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-19716398624787/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (63195482440299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-542790797735269/5687000000000000 : ℚ), (-27896665880057209/456171250000000000 : ℚ), (-1010101882262983/746406250000000 : ℚ)]
            pairSlope := ![(2182133555397/4442968750000 : ℚ), (39388757478502251/114042812500000000 : ℚ), (1756508132262983/746406250000000 : ℚ)]
            pairLower := ![(1591/6912 : ℚ), (1011/4496 : ℚ), (22935/27712 : ℚ)]
            pairUpper := ![(2615/5184 : ℚ), (1583/4152 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1408314187483/10000000000000 : ℚ),(352078546871/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179532620569/625000000000 : ℚ),(574504385821/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(176068935279/10000000000000 : ℚ),(2200861691/125000000000 : ℚ)⟩, ⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(742924904081/1250000000000 : ℚ),(5943399232649/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1523064957129/10000000000000 : ℚ),(152306495713/1000000000000 : ℚ)⟩, ⟨(705285276387/10000000000000 : ℚ),(176321319097/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 2 (-1/16 : ℚ)

private def cell1110LeftUpper : Fin 4 → ℚ := Function.update cell111LeftUpper 3 (3/4 : ℚ)
private def cell1110RightLower : Fin 4 → ℚ := Function.update cell11RightLower 3 (3/4 : ℚ)

private def cell11100Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-1771931846651/40000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (54327716735031/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(5986854668521/1346000000000000 : ℚ), (-683250572381089/109358750000000000 : ℚ), (-1448257976673503981/2010590000000000000 : ℚ)]
        pairSlope := ![(51754848777/821533203125 : ℚ), (1461332025455599/13669843750000000 : ℚ), (10093215824334279/6283093750000000 : ℚ)]
        pairLower := ![(-107/1728 : ℚ), (31/484 : ℚ), (193/312 : ℚ)]
        pairUpper := ![(1591/6912 : ℚ), (1011/4496 : ℚ), (18893/22208 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260578212741/10000000000000 : ℚ),(130289106371/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503034414213/5000000000000 : ℚ),(1006068828427/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1367439483/2500000000000 : ℚ),(5469757933/10000000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(68348240533/250000000000 : ℚ),(2733929621321/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(47371749507/2500000000000 : ℚ),(189486998029/10000000000000 : ℚ)⟩, ⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(1292608419227/2000000000000 : ℚ),(807880262017/1250000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-681964319279/16000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (4137575104641/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(20732461871701/5047500000000000 : ℚ), (-511442271978073/87487000000000000 : ℚ), (-146818329876173207/201059000000000000 : ℚ)]
        pairSlope := ![(385446259521/6572265625000 : ℚ), (33978600379207/341746093750000 : ℚ), (50639902556331621/31415468750000000 : ℚ)]
        pairLower := ![(-107/1728 : ℚ), (31/484 : ℚ), (193/312 : ℚ)]
        pairUpper := ![(1591/6912 : ℚ), (1011/4496 : ℚ), (18893/22208 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48711737091/2000000000000 : ℚ),(15222417841/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(940357978327/10000000000000 : ℚ),(117544747291/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(4759486603/10000000000000 : ℚ),(1189871651/2500000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(2669054649893/10000000000000 : ℚ),(1334527324947/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(176068935279/10000000000000 : ℚ),(2200861691/125000000000 : ℚ)⟩, ⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(641101153723/1000000000000 : ℚ),(6411011537231/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-1142672232443/40000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (41215545659619/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(562130061096307/116410000000000000 : ℚ), (-2164574899305659/632095000000000000 : ℚ), (-3054759481080607/3880400000000000 : ℚ)]
        pairSlope := ![(727146468171/28420410156250 : ℚ), (1328081697670167/15802375000000000 : ℚ), (1282846817802641/757890625000000 : ℚ)]
        pairLower := ![(-67/648 : ℚ), (7/162 : ℚ), (1801/2776 : ℚ)]
        pairUpper := ![(817/4608 : ℚ), (1979/9680 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168040034181/10000000000000 : ℚ),(84020017091/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190812711387/2500000000000 : ℚ),(763250845549/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(10917405861/5000000000000 : ℚ),(21834811723/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(777310414493/2500000000000 : ℚ),(3109241657973/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1873034937/200000000000 : ℚ),(93651746851/10000000000000 : ℚ)⟩, ⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-2181112517749/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (15567800168657/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(63954297154707/14551250000000000 : ℚ), (-2010867604545089/632095000000000000 : ℚ), (-38769756680499679/48505000000000000 : ℚ)]
        pairSlope := ![(5378312736189/227363281250000 : ℚ), (1228143710244429/15802375000000000 : ℚ), (644584470442827/378945312500000 : ℚ)]
        pairLower := ![(-67/648 : ℚ), (7/162 : ℚ), (1801/2776 : ℚ)]
        pairUpper := ![(817/4608 : ℚ), (1979/9680 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77896875633/5000000000000 : ℚ),(155793751267/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(707627280393/10000000000000 : ℚ),(353813640197/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(19492809623/10000000000000 : ℚ),(2436601203/1250000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(3042700391353/10000000000000 : ℚ),(1521350195677/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(21472933073/2500000000000 : ℚ),(85891732293/10000000000000 : ℚ)⟩, ⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
    )
  )
private theorem cell11100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell1110LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11100Data) reserveBounds (by decide +kernel)

private def cell11101LeftUpper : Fin 4 → ℚ := Function.update cell111LeftUpper 0 (7/8 : ℚ)
private def cell11101RightLower : Fin 4 → ℚ := Function.update cell1110RightLower 0 (7/8 : ℚ)

private def cell111010Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-15375898759803/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (76872247405101/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-41334358128517/10237000000000000 : ℚ), (-683250572381089/109358750000000000 : ℚ), (-2316610681178869809/2010590000000000000 : ℚ)]
        pairSlope := ![(321429446208/2499267578125 : ℚ), (1461332025455599/13669843750000000 : ℚ), (6665090897298873/3141546875000000 : ℚ)]
        pairLower := ![(37/1152 : ℚ), (31/484 : ℚ), (505/624 : ℚ)]
        pairUpper := ![(11569/41472 : ℚ), (1011/4496 : ℚ), (41101/44416 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452232316463/10000000000000 : ℚ),(28264519779/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1423560137131/10000000000000 : ℚ),(355890034283/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(929443429/10000000000000 : ℚ),(92944343/1000000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(1411979324587/2500000000000 : ℚ),(5647917298349/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(318390624869/10000000000000 : ℚ),(31839062487/1000000000000 : ℚ)⟩, ⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(8110449958253/10000000000000 : ℚ),(4055224979127/5000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-5978454360617/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (29573163740131/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-388815986933853/102370000000000000 : ℚ), (-511442271978073/87487000000000000 : ℚ), (-2367874580010070317/2010590000000000000 : ℚ)]
        pairSlope := ![(1508213929536/12496337890625 : ℚ), (33978600379207/341746093750000 : ℚ), (33704965128998553/15707734375000000 : ℚ)]
        pairLower := ![(37/1152 : ℚ), (31/484 : ℚ), (505/624 : ℚ)]
        pairUpper := ![(11569/41472 : ℚ), (1011/4496 : ℚ), (41101/44416 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53379056791/1250000000000 : ℚ),(427032454329/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67211735773/500000000000 : ℚ),(1344234715461/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(391318543/5000000000000 : ℚ),(782637087/10000000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(698559947207/1250000000000 : ℚ),(5588479577657/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(149350718991/5000000000000 : ℚ),(298701437983/10000000000000 : ℚ)⟩, ⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(8079055586597/10000000000000 : ℚ),(4039527793299/5000000000000 : ℚ)⟩] }
    )
    (.split 0 (13/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-23437737266031/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (20047911003639/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1955495995846309/88050000000000000 : ℚ), (-59518850753442277/7830650000000000000 : ℚ), (-27631621620493/18593750000000 : ℚ)]
          pairSlope := ![(6244616466477/28662109375000 : ℚ), (55264139442787947/489415625000000000 : ℚ), (46225371620493/18593750000000 : ℚ)]
          pairLower := ![(4787/41472 : ℚ), (353/4668 : ℚ), (1129/1248 : ℚ)]
          pairUpper := ![(1699/5184 : ℚ), (1011/4496 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137869042741/2000000000000 : ℚ),(344672606853/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(464072013973/2500000000000 : ℚ),(1856288055893/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(918507761/312500000000 : ℚ),(29392248353/10000000000000 : ℚ)⟩, ⟨(938292871/1000000000000 : ℚ),(9382928711/10000000000000 : ℚ)⟩, ⟨(305178724881/400000000000 : ℚ),(3814734061013/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(245978215527/5000000000000 : ℚ),(98391286211/2000000000000 : ℚ)⟩, ⟨(177908665971/10000000000000 : ℚ),(44477166493/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-1836895141961/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (7772981184727/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-622873230362199/29350000000000000 : ℚ), (-6973061262744403/978831250000000000 : ℚ), (-28375192396753/18593750000000 : ℚ)]
          pairSlope := ![(11849852007387/57324218750000 : ℚ), (25721130309334227/244707812500000000 : ℚ), (46968942396753/18593750000000 : ℚ)]
          pairLower := ![(4787/41472 : ℚ), (353/4668 : ℚ), (1129/1248 : ℚ)]
          pairUpper := ![(1699/5184 : ℚ), (1011/4496 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65603397927/1000000000000 : ℚ),(656033979271/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441646658223/2500000000000 : ℚ),(1766586632893/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26384461269/10000000000000 : ℚ),(2638446127/1000000000000 : ℚ)⟩, ⟨(8246517967/10000000000000 : ℚ),(515407373/625000000000 : ℚ)⟩, ⟨(1518267257469/2000000000000 : ℚ),(3795668143673/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9305357379/200000000000 : ℚ),(465267868951/10000000000000 : ℚ)⟩, ⟨(165117591769/10000000000000 : ℚ),(16511759177/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-751933900263/8000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (87241500212013/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-105879881118509/8848000000000000 : ℚ), (-4925060796193991/848532500000000000 : ℚ), (-252673203803169/169140625000000 : ℚ)]
          pairSlope := ![(28447705219761/172812500000000 : ℚ), (21208285027454283/212133125000000000 : ℚ), (421813828803169/169140625000000 : ℚ)]
          pairLower := ![(547/6912 : ℚ), (31/484 : ℚ), (21419/23584 : ℚ)]
          pairUpper := ![(6065/20736 : ℚ), (4001/18672 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(552892573721/10000000000000 : ℚ),(276446286861/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1615583337259/10000000000000 : ℚ),(80779166863/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2652013437/2500000000000 : ℚ),(10608053749/10000000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(7710644077051/10000000000000 : ℚ),(1927661019263/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(361814291029/10000000000000 : ℚ),(36181429103/1000000000000 : ℚ)⟩, ⟨(39046295161/2500000000000 : ℚ),(31237036129/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-7336422969411/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (33687409491131/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-71666692787631/6320000000000000 : ℚ), (-9198598601174313/1697065000000000000 : ℚ), (-1037986672590221/676562500000000 : ℚ)]
          pairSlope := ![(3828985047783/24687500000000 : ℚ), (19681968161452179/212133125000000000 : ℚ), (1714549172590221/676562500000000 : ℚ)]
          pairLower := ![(547/6912 : ℚ), (31/484 : ℚ), (21419/23584 : ℚ)]
          pairUpper := ![(6065/20736 : ℚ), (4001/18672 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(524030212099/10000000000000 : ℚ),(5240302121/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38281147149/250000000000 : ℚ),(1531245885961/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(373778987/400000000000 : ℚ),(2336118669/2500000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(3836805174633/5000000000000 : ℚ),(7673610349267/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(85061104269/2500000000000 : ℚ),(340244417077/10000000000000 : ℚ)⟩, ⟨(72303399023/5000000000000 : ℚ),(144606798047/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1110RightLower) (realVector cell11101LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111010Data) reserveBounds (by decide +kernel)

private def cell111011LeftUpper : Fin 4 → ℚ := Function.update cell111LeftUpper 0 (15/16 : ℚ)
private def cell111011RightLower : Fin 4 → ℚ := Function.update cell11101RightLower 0 (15/16 : ℚ)

private def cell1110110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 2 (-5/32 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-8105246683689/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (10273437232263/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3231518636029/81390000000000000 : ℚ), (-180963496250217/78570680000000000 : ℚ), (-33538258329062997679/28502335000000000000 : ℚ)]
          pairSlope := ![(519458722209/13247070312500 : ℚ), (6147467231386943/122766687500000000 : ℚ), (239096145947585031/111337246093750000 : ℚ)]
          pairLower := ![(7/6912 : ℚ), (267/5012 : ℚ), (4577/5552 : ℚ)]
          pairUpper := ![(8195/55296 : ℚ), (2599/19360 : ℚ), (153817/166656 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119194804171/5000000000000 : ℚ),(238389608343/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(237811047043/2500000000000 : ℚ),(951244188173/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5137/625000000000 : ℚ),(82193/10000000000000 : ℚ)⟩, ⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(5936834309941/10000000000000 : ℚ),(2968417154971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(57717717993/10000000000000 : ℚ),(28858858997/5000000000000 : ℚ)⟩, ⟨(441908649/100000000000 : ℚ),(44190864901/10000000000000 : ℚ)⟩, ⟨(8053694170387/10000000000000 : ℚ),(2013423542597/2500000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-622866705193/16000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (781132043439/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-587488535761/16278000000000000 : ℚ), (-1293868542157139/613833437500000000 : ℚ), (-6858549773402715531/5700467000000000000 : ℚ)]
          pairSlope := ![(47216516337/1324707031250 : ℚ), (2791388343507071/61383343750000000 : ℚ), (120950365814999553/55668623046875000 : ℚ)]
          pairLower := ![(7/6912 : ℚ), (267/5012 : ℚ), (4577/5552 : ℚ)]
          pairUpper := ![(8195/55296 : ℚ), (2599/19360 : ℚ), (153817/166656 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22245239471/1000000000000 : ℚ),(222452394711/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(443825024681/5000000000000 : ℚ),(887650049363/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3639/625000000000 : ℚ),(2329/400000000000 : ℚ)⟩, ⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(1175957149537/2000000000000 : ℚ),(2939892873843/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26231427077/5000000000000 : ℚ),(10492570831/2000000000000 : ℚ)⟩, ⟨(39969392549/10000000000000 : ℚ),(799387851/200000000000 : ℚ)⟩, ⟨(8021476267081/10000000000000 : ℚ),(4010738133541/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-14268418683013/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (73337966252343/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-283407277101827/39075000000000000 : ℚ), (-236807653146948587/19446590000000000000 : ℚ), (-32143120057392682291/26500120000000000000 : ℚ)]
          pairSlope := ![(1373836720059/12719726562500 : ℚ), (15418314042699799/121541187500000000 : ℚ), (452988036267940761/207032187500000000 : ℚ)]
          pairLower := ![(4199/55296 : ℚ), (4983/40096 : ℚ), (37201/44416 : ℚ)]
          pairUpper := ![(6007/27648 : ℚ), (1979/9680 : ℚ), (77429/83328 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104914843257/2500000000000 : ℚ),(419659373029/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679055243077/5000000000000 : ℚ),(271622097231/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1186126039/1250000000000 : ℚ),(9489008313/10000000000000 : ℚ)⟩, ⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(1239284318501/2000000000000 : ℚ),(3098210796253/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(162137532763/10000000000000 : ℚ),(40534383191/2500000000000 : ℚ)⟩, ⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(4100853673909/5000000000000 : ℚ),(8201707347819/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-5540169529759/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (28174477747207/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-530567150364623/78150000000000000 : ℚ), (-222778341401534547/19446590000000000000 : ℚ), (-513817653098622249/414064375000000000 : ℚ)]
          pairSlope := ![(1276923740013/12719726562500 : ℚ), (718266711671047/6077059375000000 : ℚ), (114637568877479613/51758046875000000 : ℚ)]
          pairLower := ![(4199/55296 : ℚ), (4983/40096 : ℚ), (37201/44416 : ℚ)]
          pairUpper := ![(6007/27648 : ℚ), (1979/9680 : ℚ), (77429/83328 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395726394981/10000000000000 : ℚ),(197863197491/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(640329039709/5000000000000 : ℚ),(1280658079419/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8341486187/10000000000000 : ℚ),(2085371547/2500000000000 : ℚ)⟩, ⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(47982375763/78125000000 : ℚ),(1228348819533/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9388868859/625000000000 : ℚ),(30044380349/2000000000000 : ℚ)⟩, ⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(408582637649/500000000000 : ℚ),(8171652752981/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-5/32 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-11496558597083/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (64012468335201/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-189375061492127/61730000000000000 : ℚ), (-180963496250217/78570680000000000 : ℚ), (-7043630992669/4687500000000 : ℚ)]
          pairSlope := ![(1840340218491/24113281250000 : ℚ), (6147467231386943/122766687500000000 : ℚ), (11731130992669/4687500000000 : ℚ)]
          pairLower := ![(1777/41472 : ℚ), (267/5012 : ℚ), (10129/11104 : ℚ)]
          pairUpper := ![(1325/6912 : ℚ), (2599/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338134076383/10000000000000 : ℚ),(10566689887/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1185416080281/10000000000000 : ℚ),(592708040141/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(404806619/2000000000000 : ℚ),(253004137/1250000000000 : ℚ)⟩, ⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(975315736843/1250000000000 : ℚ),(1560505178949/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2312505623/200000000000 : ℚ),(115625281151/10000000000000 : ℚ)⟩, ⟨(441908649/100000000000 : ℚ),(44190864901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-4446086237737/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (24493700396539/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-87715965676077/30865000000000000 : ℚ), (-1293868542157139/613833437500000000 : ℚ), (-235124354050321/152343750000000 : ℚ)]
          pairSlope := ![(2120786045937/30141601562500 : ℚ), (2791388343507071/61383343750000000 : ℚ), (387468104050321/152343750000000 : ℚ)]
          pairLower := ![(1777/41472 : ℚ), (267/5012 : ℚ), (10129/11104 : ℚ)]
          pairUpper := ![(1325/6912 : ℚ), (2599/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39697198551/1250000000000 : ℚ),(317577588409/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139168752253/1250000000000 : ℚ),(44534000721/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1729076593/10000000000000 : ℚ),(864538297/5000000000000 : ℚ)⟩, ⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(7766754443513/10000000000000 : ℚ),(3883377221757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(106459251701/10000000000000 : ℚ),(53229625851/5000000000000 : ℚ)⟩, ⟨(39969392549/10000000000000 : ℚ),(799387851/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3721690416953/40000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (86685572226051/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7266297982056049/473110000000000000 : ℚ), (-236807653146948587/19446590000000000000 : ℚ), (-106897059528191/70458984375000 : ℚ)]
          pairSlope := ![(9191103288408/57752685546875 : ℚ), (15418314042699799/121541187500000000 : ℚ), (177356043903191/70458984375000 : ℚ)]
          pairLower := ![(38033/331776 : ℚ), (4983/40096 : ℚ), (81617/88832 : ℚ)]
          pairUpper := ![(889/3456 : ℚ), (1979/9680 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34206713391/625000000000 : ℚ),(547307414257/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(401322093639/2500000000000 : ℚ),(1605288374557/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1803151353/625000000000 : ℚ),(28850421649/10000000000000 : ℚ)⟩, ⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(7955549926187/10000000000000 : ℚ),(1988887481547/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3996738181/156250000000 : ℚ),(51158248717/2000000000000 : ℚ)⟩, ⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-7260947233887/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (6693290131231/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6880489958001941/473110000000000000 : ℚ), (-222778341401534547/19446590000000000000 : ℚ), (-146418614660433/93945312500000 : ℚ)]
          pairSlope := ![(17262164156373/115505371093750 : ℚ), (718266711671047/6077059375000000 : ℚ), (240363927160433/93945312500000 : ℚ)]
          pairLower := ![(38033/331776 : ℚ), (4983/40096 : ℚ), (81617/88832 : ℚ)]
          pairUpper := ![(889/3456 : ℚ), (1979/9680 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(518639088133/10000000000000 : ℚ),(259319544067/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190150287819/1250000000000 : ℚ),(1521202302553/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25889159167/10000000000000 : ℚ),(12641191/4882812500 : ℚ)⟩, ⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(3960962850891/5000000000000 : ℚ),(7921925701783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2390022969/100000000000 : ℚ),(239002296901/10000000000000 : ℚ)⟩, ⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11101RightLower) (realVector cell111011LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110110Data) reserveBounds (by decide +kernel)

private def cell1110111LeftUpper : Fin 4 → ℚ := Function.update cell111LeftUpper 3 (7/8 : ℚ)
private def cell1110111RightLower : Fin 4 → ℚ := Function.update cell111011RightLower 3 (7/8 : ℚ)

private def cell11101110Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-6010499980487/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (42552474439221/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(158845513654751/240085000000000000 : ℚ), (-2099778895970459/1316435000000000000 : ℚ), (-11115870521511933/9245000000000000 : ℚ)]
        pairSlope := ![(2273741045667/117229003906250 : ℚ), (857857292814123/20569296875000000 : ℚ), (78593418305409/36113281250000 : ℚ)]
        pairLower := ![(-13/432 : ℚ), (7/162 : ℚ), (8681/10416 : ℚ)]
        pairUpper := ![(38033/331776 : ℚ), (4983/40096 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(176779411189/10000000000000 : ℚ),(17677941119/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(788008785911/10000000000000 : ℚ),(98501098239/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(779544541/10000000000000 : ℚ),(389772271/5000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(6114285580437/10000000000000 : ℚ),(3057142790219/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1803151353/625000000000 : ℚ),(28850421649/10000000000000 : ℚ)⟩, ⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-2296702535663/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (3217575655437/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(283361611852743/480170000000000000 : ℚ), (-1911247960689849/1316435000000000000 : ℚ), (-386593620914209963/314330000000000000 : ℚ)]
        pairSlope := ![(2044025179641/117229003906250 : ℚ), (3101421454786557/82277187500000000 : ℚ), (676142020678131/306962890625000 : ℚ)]
        pairLower := ![(-13/432 : ℚ), (7/162 : ℚ), (8681/10416 : ℚ)]
        pairUpper := ![(38033/331776 : ℚ), (4983/40096 : ℚ), (475/512 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164050181117/10000000000000 : ℚ),(82025090559/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(731267194417/10000000000000 : ℚ),(365633597209/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(327140203/5000000000000 : ℚ),(654280407/10000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(1514708865819/2500000000000 : ℚ),(6058835463277/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(25889159167/10000000000000 : ℚ),(12641191/4882812500 : ℚ)⟩, ⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-11445818588351/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (63834440488659/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-94737064120183/28876250000000000 : ℚ), (-13473359938646649/1304180000000000000 : ℚ), (-90373394604703891/73055000000000000 : ℚ)]
        pairSlope := ![(4236788330127/56398925781250 : ℚ), (9386050171175181/81511250000000000 : ℚ), (252816231041367/114148437500000 : ℚ)]
        pairLower := ![(163/3456 : ℚ), (149/1296 : ℚ), (70489/83328 : ℚ)]
        pairUpper := ![(30925/165888 : ℚ), (3915/20048 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67328344637/2000000000000 : ℚ),(168320861593/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(295529817077/2500000000000 : ℚ),(1182119268309/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2622753351/10000000000000 : ℚ),(327844169/1250000000000 : ℚ)⟩, ⟨(29078327299/10000000000000 : ℚ),(290783273/100000000000 : ℚ)⟩, ⟨(6364906910867/10000000000000 : ℚ),(1591226727717/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(21446962177/2000000000000 : ℚ),(53617405443/5000000000000 : ℚ)⟩, ⟨(30389526479/2500000000000 : ℚ),(121558105917/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-4426100889571/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (24423579232877/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-350897536400873/115505000000000000 : ℚ), (-101111419488017/10433440000000000 : ℚ), (-18498106169361707/14611000000000000 : ℚ)]
        pairSlope := ![(1950985332918/28199462890625 : ℚ), (8721094888396107/81511250000000000 : ℚ), (1280056061112003/570742187500000 : ℚ)]
        pairLower := ![(163/3456 : ℚ), (149/1296 : ℚ), (70489/83328 : ℚ)]
        pairUpper := ![(30925/165888 : ℚ), (3915/20048 : ℚ), (239/256 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316150063539/10000000000000 : ℚ),(15807503177/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1110162692403/10000000000000 : ℚ),(277540673101/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2251324741/10000000000000 : ℚ),(1125662371/5000000000000 : ℚ)⟩, ⟨(1304873731/500000000000 : ℚ),(26097474621/10000000000000 : ℚ)⟩, ⟨(6311877708123/10000000000000 : ℚ),(1577969427031/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(98596279453/10000000000000 : ℚ),(49298139727/5000000000000 : ℚ)⟩, ⟨(112025517819/10000000000000 : ℚ),(5601275891/500000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell11101110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111011RightLower) (realVector cell1110111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11101110Data) reserveBounds (by decide +kernel)

private def cell11101111Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.split 0 (31/32 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-1691871241497/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (52768977088329/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-37771177058499/40285000000000000 : ℚ), (-141354934257594673/77798830000000000000 : ℚ), (-276746784020913717327/192692030000000000000 : ℚ)]
            pairSlope := ![(391504345542/9835205078125 : ℚ), (105736105707667029/2431213437500000000 : ℚ), (914260891250629671/376351621093750000 : ℚ)]
            pairLower := ![(683/27648 : ℚ), (491/10196 : ℚ), (19097/20832 : ℚ)]
            pairUpper := ![(29635/221184 : ℚ), (4983/40096 : ℚ), (620521/644608 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7775143573/312500000000 : ℚ),(248804594337/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977203279413/10000000000000 : ℚ),(488601639707/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(457555577/10000000000000 : ℚ),(228777789/5000000000000 : ℚ)⟩, ⟨(693584701/2500000000000 : ℚ),(554867761/2000000000000 : ℚ)⟩, ⟨(3953687080877/5000000000000 : ℚ),(1581474832351/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8791607683/2000000000000 : ℚ),(2747377401/625000000000 : ℚ)⟩, ⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(9022858363673/10000000000000 : ℚ),(4511429181837/5000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-3252970353567/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (803084533383/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-804499379123/944179687500000 : ℚ), (-64414580957757729/38899415000000000000 : ℚ), (-284002092831003714821/192692030000000000000 : ℚ)]
            pairSlope := ![(354371916456/9835205078125 : ℚ), (95636687517253729/2431213437500000000 : ℚ), (232077603669271101/94087905273437500 : ℚ)]
            pairLower := ![(683/27648 : ℚ), (491/10196 : ℚ), (19097/20832 : ℚ)]
            pairUpper := ![(29635/221184 : ℚ), (4983/40096 : ℚ), (620521/644608 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232355025253/10000000000000 : ℚ),(116177512627/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456298030331/5000000000000 : ℚ),(912596060663/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(380260927/10000000000000 : ℚ),(5941577/156250000000 : ℚ)⟩, ⟨(2383922209/10000000000000 : ℚ),(238392221/1000000000000 : ℚ)⟩, ⟨(984133490591/1250000000000 : ℚ),(7873067924729/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39754918311/10000000000000 : ℚ),(4969364789/1250000000000 : ℚ)⟩, ⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(2251423466371/2500000000000 : ℚ),(1801138773097/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-9952846371991/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (58457039356899/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-408822766374673/180830000000000000 : ℚ), (-141354934257594673/77798830000000000000 : ℚ), (-217601752521067/135546875000000 : ℚ)]
            pairSlope := ![(2472687513297/44147949218750 : ℚ), (105736105707667029/2431213437500000000 : ℚ), (353148627521067/135546875000000 : ℚ)]
            pairLower := ![(817/18432 : ℚ), (491/10196 : ℚ), (39929/41664 : ℚ)]
            pairUpper := ![(6359/41472 : ℚ), (4983/40096 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58546155129/2000000000000 : ℚ),(146365387823/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270634441467/2500000000000 : ℚ),(1082537765869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1108980501/5000000000000 : ℚ),(2217961003/10000000000000 : ℚ)⟩, ⟨(693584701/2500000000000 : ℚ),(554867761/2000000000000 : ℚ)⟩, ⟨(1783011595993/2000000000000 : ℚ),(4457528989983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15817993419/2500000000000 : ℚ),(63271973677/10000000000000 : ℚ)⟩, ⟨(35880010561/10000000000000 : ℚ),(17940005281/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-3838819440873/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (22308327082679/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-187662605465607/90415000000000000 : ℚ), (-64414580957757729/38899415000000000000 : ℚ), (-447533289275411/271093750000000 : ℚ)]
            pairSlope := ![(1128155972553/22073974609375 : ℚ), (95636687517253729/2431213437500000000 : ℚ), (718627039275411/271093750000000 : ℚ)]
            pairLower := ![(817/18432 : ℚ), (491/10196 : ℚ), (39929/41664 : ℚ)]
            pairUpper := ![(6359/41472 : ℚ), (4983/40096 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34275173579/1250000000000 : ℚ),(274201388633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(507007433697/5000000000000 : ℚ),(202802973479/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1897957073/10000000000000 : ℚ),(948978537/5000000000000 : ℚ)⟩, ⟨(2383922209/10000000000000 : ℚ),(238392221/1000000000000 : ℚ)⟩, ⟨(4448059109619/5000000000000 : ℚ),(8896118219239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(92174981/16000000000 : ℚ),(28804681563/5000000000000 : ℚ)⟩, ⟨(16163747533/5000000000000 : ℚ),(32327495067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-7208445596581/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (47711396844567/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32164233497583/181551250000000000 : ℚ), (-542043712083797/360245000000000000 : ℚ), (-166278439208723057/115154000000000000 : ℚ)]
            pairSlope := ![(192944688228/7091845703125 : ℚ), (6243401594605041/157607187500000000 : ℚ), (1370518219931639/562275390625000 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (7/162 : ℚ), (37033/40288 : ℚ)]
            pairUpper := ![(17105/147456 : ℚ), (9751/81568 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10600655289/500000000000 : ℚ),(212013105781/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88354438601/1000000000000 : ℚ),(883544386011/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2549339/2000000000000 : ℚ),(1593337/1250000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(3982773497241/5000000000000 : ℚ),(7965546994483/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5957632309/2000000000000 : ℚ),(14894080773/5000000000000 : ℚ)⟩, ⟨(16154712353/5000000000000 : ℚ),(32309424707/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-2763741758761/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (18099132914819/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-115637620382217/726205000000000000 : ℚ), (-98527842219699/72049000000000000 : ℚ), (-853272709256582647/575770000000000000 : ℚ)]
            pairSlope := ![(4331324704986/177296142578125 : ℚ), (804771114387111/22515312500000000 : ℚ), (347928982567743/140568847656250 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (7/162 : ℚ), (37033/40288 : ℚ)]
            pairUpper := ![(17105/147456 : ℚ), (9751/81568 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24676265703/1250000000000 : ℚ),(315856201/16000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(205671964941/2500000000000 : ℚ),(164537571953/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9913757/10000000000000 : ℚ),(4956879/5000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(247877030741/312500000000 : ℚ),(7932064983713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2674648601/1000000000000 : ℚ),(26746486011/10000000000000 : ℚ)⟩, ⟨(581079679/200000000000 : ℚ),(29053983951/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.split 2 (-13/64 : ℚ)
          (.cell
            { offset := ![(-1234572471923/40000000000000 : ℚ), (-305949118125173/200000000000000 : ℚ), (-17/10 : ℚ), (-7230729131063/200000000000000 : ℚ)]
              slope := ![(-43272641611809/200000000000000 : ℚ), (505286872925301/200000000000000 : ℚ), (27/10 : ℚ), (47804208261273/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-24199485839249/41010000000000000 : ℚ), (-2393328788523459/2685115000000000000 : ℚ), (-51118956609191/31787109375000 : ℚ)]
              pairSlope := ![(170798818491/6674804687500 : ℚ), (1066480889555979/41954921875000000 : ℚ), (82906065984191/31787109375000 : ℚ)]
              pairLower := ![(43/1728 : ℚ), (7/162 : ℚ), (77321/80576 : ℚ)]
              pairUpper := ![(5477/55296 : ℚ), (13679/163136 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(2249625868567/2500000000000 : ℚ),(8998503474269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212668503853/10000000000000 : ℚ),(106334251927/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(9357164313431/10000000000000 : ℚ),(1169645539179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885263115949/10000000000000 : ℚ),(17705262319/200000000000 : ℚ)⟩]
              lowerPowers := ![⟨(233327937/5000000000000 : ℚ),(3733247/80000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(1789277671843/2000000000000 : ℚ),(559149272451/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(19444302373/10000000000000 : ℚ),(9722151187/5000000000000 : ℚ)⟩, ⟨(12401158499/10000000000000 : ℚ),(24802317/20000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-2359908222011/80000000000000 : ℚ), (-125733100753299/80000000000000 : ℚ), (-7/4 : ℚ), (-110897752099/3200000000000 : ℚ)]
              slope := ![(-3273646085281/16000000000000 : ℚ), (41091144144919/16000000000000 : ℚ), (11/4 : ℚ), (18135377120223/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1809121687257/3417500000000000 : ℚ), (-429478698880629/537023000000000000 : ℚ), (-168220410174953/101718750000000 : ℚ)]
              pairSlope := ![(38100391794/1668701171875 : ℚ), (1896649429205601/83909843750000000 : ℚ), (269939160174953/101718750000000 : ℚ)]
              pairLower := ![(43/1728 : ℚ), (7/162 : ℚ), (77321/80576 : ℚ)]
              pairUpper := ![(5477/55296 : ℚ), (13679/163136 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(8980935768091/10000000000000 : ℚ),(2245233942023/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7921268007/400000000000 : ℚ),(12376981261/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(2334724099143/2500000000000 : ℚ),(9338896396573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412167661823/5000000000000 : ℚ),(824335323647/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(387965379/10000000000000 : ℚ),(19398269/500000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(1115995254083/1250000000000 : ℚ),(1785592406533/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(17321472843/10000000000000 : ℚ),(4330368211/2500000000000 : ℚ)⟩, ⟨(5477816623/5000000000000 : ℚ),(10955633247/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-9839576094627/200000000000000 : ℚ)]
              slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (11607454190763/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-55062663376357/20100000000000000 : ℚ), (-8518337074352203/2672860000000000000 : ℚ), (-788902195483189/489521484375000 : ℚ)]
              pairSlope := ![(348732371097/6542968750000 : ℚ), (896852434023819/16705375000000000 : ℚ), (1278423679858189/489521484375000 : ℚ)]
              pairLower := ![(1699/27648 : ℚ), (205/2592 : ℚ), (1239089/1289216 : ℚ)]
              pairUpper := ![(3709/27648 : ℚ), (9751/81568 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(289399296899/10000000000000 : ℚ),(2893992969/100000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(537382138461/5000000000000 : ℚ),(1074764276923/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(107166753/200000000000 : ℚ),(5358337651/10000000000000 : ℚ)⟩, ⟨(10590608951/10000000000000 : ℚ),(1323826119/1250000000000 : ℚ)⟩, ⟨(1123071517091/1250000000000 : ℚ),(8984572136729/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(44106378883/10000000000000 : ℚ),(11026594721/2500000000000 : ℚ)⟩, ⟨(16154712353/5000000000000 : ℚ),(32309424707/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-758865336311/16000000000000 : ℚ)]
              slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4428688269203/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-8414835818101/3350000000000000 : ℚ), (-7813820062484091/2672860000000000000 : ℚ), (-67609134329273/40793457031250 : ℚ)]
              pairSlope := ![(39634656237/817871093750 : ℚ), (4072634156461023/83526875000000000 : ℚ), (108402591360523/40793457031250 : ℚ)]
              pairLower := ![(1699/27648 : ℚ), (205/2592 : ℚ), (1239089/1289216 : ℚ)]
              pairUpper := ![(3709/27648 : ℚ), (9751/81568 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54204666879/2000000000000 : ℚ),(67755833599/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503260030591/5000000000000 : ℚ),(1006520061183/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(291297379/625000000000 : ℚ),(932151613/2000000000000 : ℚ)⟩, ⟨(9328823483/10000000000000 : ℚ),(2332205871/2500000000000 : ℚ)⟩, ⟨(1793354869527/2000000000000 : ℚ),(2241693586909/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(4986445451/1250000000000 : ℚ),(39891563609/10000000000000 : ℚ)⟩, ⟨(581079679/200000000000 : ℚ),(29053983951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
    (.split 0 (31/32 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-15678316443711/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (77820776809029/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2096021164279099/205917500000000000 : ℚ), (-840344157151364061/77406670000000000000 : ℚ), (-191380414394353/125380859375000 : ℚ)]
          pairSlope := ![(12392683956792/100545654296875 : ℚ), (28505109517057537/241895843750000000 : ℚ), (316761273769353/125380859375000 : ℚ)]
          pairLower := ![(21643/221184 : ℚ), (9751/81568 : ℚ), (153817/166656 : ℚ)]
          pairUpper := ![(4603/20736 : ℚ), (3915/20048 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18445078169/400000000000 : ℚ),(230563477113/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1441125496463/10000000000000 : ℚ),(90070343529/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3763155159/2000000000000 : ℚ),(4703943949/2500000000000 : ℚ)⟩, ⟨(16154712353/5000000000000 : ℚ),(32309424707/10000000000000 : ℚ)⟩, ⟨(8053694170387/10000000000000 : ℚ),(2013423542597/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(171811874027/10000000000000 : ℚ),(42952968507/2500000000000 : ℚ)⟩, ⟨(30389526479/2500000000000 : ℚ),(121558105917/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-6098239543407/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (29948868434177/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-984928652395999/102958750000000000 : ℚ), (-78884923493800829/7740667000000000000 : ℚ), (-393247756314809/250761718750000 : ℚ)]
          pairSlope := ![(11550991553838/100545654296875 : ℚ), (265002533109597493/2418958437500000000 : ℚ), (644009475064809/250761718750000 : ℚ)]
          pairLower := ![(21643/221184 : ℚ), (9751/81568 : ℚ), (153817/166656 : ℚ)]
          pairUpper := ![(4603/20736 : ℚ), (3915/20048 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(435588538813/10000000000000 : ℚ),(217794269407/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1361312201553/10000000000000 : ℚ),(680656100777/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16751369449/10000000000000 : ℚ),(335027389/200000000000 : ℚ)⟩, ⟨(581079679/200000000000 : ℚ),(29053983951/10000000000000 : ℚ)⟩, ⟨(8021476267081/10000000000000 : ℚ),(4010738133541/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(159356203447/10000000000000 : ℚ),(19919525431/1250000000000 : ℚ)⟩, ⟨(112025517819/10000000000000 : ℚ),(5601275891/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-2779471725891/40000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (72131281080003/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-91512687956083/12782500000000000 : ℚ), (-25103258561303403/2509460000000000000 : ℚ), (-15494410835147/10117187500000 : ℚ)]
          pairSlope := ![(10213752319731/99863281250000 : ℚ), (17613612263075607/156841250000000000 : ℚ), (25611598335147/10117187500000 : ℚ)]
          pairLower := ![(1681/20736 : ℚ), (149/1296 : ℚ), (298217/322304 : ℚ)]
          pairUpper := ![(2825/13824 : ℚ), (7787/40784 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(408745842041/10000000000000 : ℚ),(204372921021/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333941116111/2500000000000 : ℚ),(267152892889/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11320754409/10000000000000 : ℚ),(1132075441/1000000000000 : ℚ)⟩, ⟨(29078327299/10000000000000 : ℚ),(290783273/100000000000 : ℚ)⟩, ⟨(810811862973/1000000000000 : ℚ),(8108118629731/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6870823103/500000000000 : ℚ),(137416462061/10000000000000 : ℚ)⟩, ⟨(57193538551/5000000000000 : ℚ),(114387077103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-5393461172887/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (27697383198903/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-171057784377029/25565000000000000 : ℚ), (-367679076543781/39210312500000000 : ℚ), (-49351616541359/31363281250000 : ℚ)]
          pairSlope := ![(1894490645967/19972656250000 : ℚ), (327049924693761/3136825000000000 : ℚ), (80714897791359/31363281250000 : ℚ)]
          pairLower := ![(1681/20736 : ℚ), (149/1296 : ℚ), (298217/322304 : ℚ)]
          pairUpper := ![(2825/13824 : ℚ), (7787/40784 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385247226633/10000000000000 : ℚ),(192623613317/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(629485981793/5000000000000 : ℚ),(1258971963587/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9984297323/10000000000000 : ℚ),(2496074331/2500000000000 : ℚ)⟩, ⟨(1304873731/500000000000 : ℚ),(26097474621/10000000000000 : ℚ)⟩, ⟨(8076690282969/10000000000000 : ℚ),(807669028297/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(63464082179/5000000000000 : ℚ),(126928164359/10000000000000 : ℚ)⟩, ⟨(10529820807/1000000000000 : ℚ),(105298208071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell11101111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1110111RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11101111Data) reserveBounds (by decide +kernel)

private theorem cell1110111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111011RightLower) (realVector cell111LeftUpper) :=
  covered_rational_split 3 cell11101110Proof cell11101111Proof

private theorem cell111011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11101RightLower) (realVector cell111LeftUpper) :=
  covered_rational_split 0 cell1110110Proof cell1110111Proof

private theorem cell11101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1110RightLower) (realVector cell111LeftUpper) :=
  covered_rational_split 0 cell111010Proof cell111011Proof

private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  covered_rational_split 3 cell11100Proof cell11101Proof

private def cell1111Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-24792643774243/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (103850023815369/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-24950573020871/1160625000000000 : ℚ), (-110781574449723779/2138155000000000000 : ℚ), (-91908159744542987/108951500000000000 : ℚ)]
          pairSlope := ![(579965905107/2417968750000 : ℚ), (17143882424644107/53453875000000000 : ℚ), (23995619700461331/13618937500000000 : ℚ)]
          pairLower := ![(673/6912 : ℚ), (1979/9680 : ℚ), (4217/6240 : ℚ)]
          pairUpper := ![(1265/3456 : ℚ), (813/2248 : ℚ), (9739/11104 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(729195405123/10000000000000 : ℚ),(182298851281/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1923148589173/10000000000000 : ℚ),(961574294587/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18565669021/10000000000000 : ℚ),(9282834511/5000000000000 : ℚ)⟩, ⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(13885813307/40000000000 : ℚ),(3471453326751/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(662972230251/10000000000000 : ℚ),(165743057563/2500000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(1754422841791/2500000000000 : ℚ),(1403538273433/2000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-9725535270287/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (40306684468941/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7968867648989/386875000000000 : ℚ), (-214194278334340373/4276310000000000000 : ℚ), (-747422132981168093/871612000000000000 : ℚ)]
          pairSlope := ![(1381399183089/6044921875000 : ℚ), (1641886000882457/5345387500000000 : ℚ), (48281923909131159/27237875000000000 : ℚ)]
          pairLower := ![(673/6912 : ℚ), (1979/9680 : ℚ), (4217/6240 : ℚ)]
          pairUpper := ![(1265/3456 : ℚ), (813/2248 : ℚ), (9739/11104 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(694681090733/10000000000000 : ℚ),(347340545367/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366424404263/2000000000000 : ℚ),(458030505329/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16524608179/10000000000000 : ℚ),(826230409/500000000000 : ℚ)⟩, ⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(3404099777251/10000000000000 : ℚ),(851024944313/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(630479800663/10000000000000 : ℚ),(78809975083/1250000000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(3485908748787/5000000000000 : ℚ),(278872699903/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-38131610130027/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (136183222426599/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6596417475733897/111590000000000000 : ℚ), (-110781574449723779/2138155000000000000 : ℚ), (-16970841286319/12643750000000 : ℚ)]
          pairSlope := ![(42088920360831/108974609375000 : ℚ), (17143882424644107/53453875000000000 : ℚ), (29614591286319/12643750000000 : ℚ)]
          pairLower := ![(817/4608 : ℚ), (1979/9680 : ℚ), (10457/12480 : ℚ)]
          pairUpper := ![(1157/2592 : ℚ), (813/2248 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1121517944999/10000000000000 : ℚ),(224303589/2000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1260955763209/5000000000000 : ℚ),(2521911526419/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1873034937/200000000000 : ℚ),(93651746851/10000000000000 : ℚ)⟩, ⟨(34393802121/2500000000000 : ℚ),(27515041697/2000000000000 : ℚ)⟩, ⟨(3101628763697/5000000000000 : ℚ),(1240651505479/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(641792214591/10000000000000 : ℚ),(10028003353/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-15077803588397/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (53279034538301/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-400675161561339/6974375000000000 : ℚ), (-214194278334340373/4276310000000000000 : ℚ), (-86984084985853/63218750000000 : ℚ)]
          pairSlope := ![(81179211543147/217949218750000 : ℚ), (1641886000882457/5345387500000000 : ℚ), (150202834985853/63218750000000 : ℚ)]
          pairLower := ![(817/4608 : ℚ), (1979/9680 : ℚ), (10457/12480 : ℚ)]
          pairUpper := ![(1157/2592 : ℚ), (813/2248 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538492985299/5000000000000 : ℚ),(1076985970599/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484354859439/2000000000000 : ℚ),(605443574299/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21472933073/2500000000000 : ℚ),(85891732293/10000000000000 : ℚ)⟩, ⟨(63538755723/5000000000000 : ℚ),(127077511447/10000000000000 : ℚ)⟩, ⟨(1537161314193/2500000000000 : ℚ),(6148645256773/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(38123184751/625000000000 : ℚ),(609970956017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-19457885551503/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (89156382782211/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-569688127689757/53990000000000000 : ℚ), (-2675173856362523/61984000000000000 : ℚ), (-38013583598531329/42010000000000000 : ℚ)]
          pairSlope := ![(376994880423/2108984375000 : ℚ), (2237756811444099/7748000000000000 : ℚ), (1205985951962623/656406250000000 : ℚ)]
          pairLower := ![(161/2592 : ℚ), (121/648 : ℚ), (7789/11104 : ℚ)]
          pairUpper := ![(743/2304 : ℚ), (1669/4840 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(572290751513/10000000000000 : ℚ),(286145375757/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412761031399/2500000000000 : ℚ),(1651044125597/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1378971789/2500000000000 : ℚ),(5515887157/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(479861701909/1250000000000 : ℚ),(3838893615273/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(29433854091/625000000000 : ℚ),(470941665457/10000000000000 : ℚ)⟩, ⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-7598671426119/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (34448813115057/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-270551350164159/26995000000000000 : ℚ), (-12890947891936329/309920000000000000 : ℚ), (-154759673698693/168040000000000 : ℚ)]
          pairSlope := ![(17829430403859/105449218750000 : ℚ), (2136863259645741/7748000000000000 : ℚ), (242947672491247/131281250000000 : ℚ)]
          pairLower := ![(161/2592 : ℚ), (121/648 : ℚ), (7789/11104 : ℚ)]
          pairUpper := ![(743/2304 : ℚ), (1669/4840 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(542762244721/10000000000000 : ℚ),(271381122361/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1565855141593/10000000000000 : ℚ),(782927570797/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4800372253/10000000000000 : ℚ),(2400186127/5000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(3771431199639/10000000000000 : ℚ),(94285779991/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(445033221731/10000000000000 : ℚ),(111258305433/2500000000000 : ℚ)⟩, ⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
      (.split 0 (15/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-6145594958721/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (4755049700193/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-648359765544623/16412500000000000 : ℚ), (-414145108499680881/9069695000000000000 : ℚ), (-88669455330101/64746093750000 : ℚ)]
            pairSlope := ![(2420183733363/8013916015625 : ℚ), (67133224788183323/226742375000000000 : ℚ), (153415549080101/64746093750000 : ℚ)]
            pairLower := ![(4171/27648 : ℚ), (3915/20048 : ℚ), (18893/22208 : ℚ)]
            pairUpper := ![(671/1728 : ℚ), (1669/4840 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225940991129/2500000000000 : ℚ),(903763964517/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2201411898237/10000000000000 : ℚ),(1100705949119/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60555900459/10000000000000 : ℚ),(3027795023/500000000000 : ℚ)⟩, ⟨(30389526479/2500000000000 : ℚ),(121558105917/10000000000000 : ℚ)⟩, ⟨(1292608419227/2000000000000 : ℚ),(807880262017/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(564351433587/10000000000000 : ℚ),(141087858397/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-12101821478891/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (9264493298159/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-625565666113949/16412500000000000 : ℚ), (-79886226647958377/1813939000000000000 : ℚ), (-727410246580843/517968750000000 : ℚ)]
            pairSlope := ![(9269521858881/32055664062500 : ℚ), (6414270048415537/22674237500000000 : ℚ), (1245378996580843/517968750000000 : ℚ)]
            pairLower := ![(4171/27648 : ℚ), (3915/20048 : ℚ), (18893/22208 : ℚ)]
            pairUpper := ![(671/1728 : ℚ), (1669/4840 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864415819919/10000000000000 : ℚ),(10805197749/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131597916167/625000000000 : ℚ),(2105566658673/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55091587861/10000000000000 : ℚ),(27545793931/5000000000000 : ℚ)⟩, ⟨(112025517819/10000000000000 : ℚ),(5601275891/500000000000 : ℚ)⟩, ⟨(641101153723/1000000000000 : ℚ),(6411011537231/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(535094123309/10000000000000 : ℚ),(53509412331/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (1/32 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-21251932251273/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (94247318834559/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1401314344337927/68930000000000000 : ℚ), (-38577216186314143/1291925000000000000 : ℚ), (-638712162948037/460859375000000 : ℚ)]
              pairSlope := ![(12945972407283/67314453125000 : ℚ), (17569945475414199/80745312500000000 : ℚ), (1099571537948037/460859375000000 : ℚ)]
              pairLower := ![(215/1728 : ℚ), (121/648 : ℚ), (35765/41664 : ℚ)]
              pairUpper := ![(12053/41472 : ℚ), (10677/40096 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312528415459/5000000000000 : ℚ),(625056830919/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(872660359579/5000000000000 : ℚ),(1745320719159/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1799640479/500000000000 : ℚ),(35992809581/10000000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(264876001481/400000000000 : ℚ),(3310950018513/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(177823224633/5000000000000 : ℚ),(355646449267/10000000000000 : ℚ)⟩, ⟨(35103476979/1250000000000 : ℚ),(280827815833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-8312846371897/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (1459016252089/3200000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1334292096809161/68930000000000000 : ℚ), (-2304648817514973/80745312500000000 : ℚ), (-131020547850761/92171875000000 : ℚ)]
              pairSlope := ![(3056806283823/16828613281250 : ℚ), (16625127092531769/80745312500000000 : ℚ), (223192422850761/92171875000000 : ℚ)]
              pairLower := ![(215/1728 : ℚ), (121/648 : ℚ), (35765/41664 : ℚ)]
              pairUpper := ![(12053/41472 : ℚ), (10677/40096 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37110921303/625000000000 : ℚ),(593774740849/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1657973013737/10000000000000 : ℚ),(828986506869/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(16215505401/5000000000000 : ℚ),(32431010803/10000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(6571544963889/10000000000000 : ℚ),(657154496389/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(167168902133/5000000000000 : ℚ),(334337804267/10000000000000 : ℚ)⟩, ⟨(6571243199/250000000000 : ℚ),(262849727961/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-1285228977551/8000000000000 : ℚ)]
              slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (24452959573503/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-412168552086147/8170000000000000 : ℚ), (-2320033625149887/36562000000000000 : ℚ), (-38298680617709/27109375000000 : ℚ)]
              pairSlope := ![(630102944619/1994628906250 : ℚ), (790080521320611/2285125000000000 : ℚ), (65408055617709/27109375000000 : ℚ)]
              pairLower := ![(697/3456 : ℚ), (335/1296 : ℚ), (2341/2688 : ℚ)]
              pairUpper := ![(3725/10368 : ℚ), (483/1432 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(945021307021/10000000000000 : ℚ),(472510653511/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141510182717/625000000000 : ℚ),(2264162923473/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(33152740043/2500000000000 : ℚ),(132610960173/10000000000000 : ℚ)⟩, ⟨(259171638789/10000000000000 : ℚ),(25917163879/1000000000000 : ℚ)⟩, ⟨(688533068487/1000000000000 : ℚ),(6885330684871/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(157617519227/2500000000000 : ℚ),(630470076909/10000000000000 : ℚ)⟩, ⟨(265815994117/5000000000000 : ℚ),(106326397647/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-12664741576869/80000000000000 : ℚ)]
              slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (47682284153911/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-79656309622611/1634000000000000 : ℚ), (-11240477517091393/182810000000000000 : ℚ), (-9823626248249/6777343750000 : ℚ)]
              pairSlope := ![(301600965024/997314453125 : ℚ), (3788501990281893/11425625000000000 : ℚ), (16600969998249/6777343750000 : ℚ)]
              pairLower := ![(697/3456 : ℚ), (335/1296 : ℚ), (2341/2688 : ℚ)]
              pairUpper := ![(3725/10368 : ℚ), (483/1432 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452312199173/5000000000000 : ℚ),(904624398347/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43347531049/200000000000 : ℚ),(2167376552451/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(7650545267/625000000000 : ℚ),(122408724273/10000000000000 : ℚ)⟩, ⟨(242219701801/10000000000000 : ℚ),(121109850901/5000000000000 : ℚ)⟩, ⟨(6837910476523/10000000000000 : ℚ),(1709477619131/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(37438294899/625000000000 : ℚ),(119802543677/2000000000000 : ℚ)⟩, ⟨(7867401897/156250000000 : ℚ),(503513721409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1/4,0] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesThirdPart002
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,0] : Fin 4 → ℝ) i) ((![1,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,1,-1/4,0] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfEta19FacesThirdPart000.checkedPacket, HlawkaHalfEta19FacesThirdPart002.checkedPacket⟩

#print axioms solution
