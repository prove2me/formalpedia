-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_002
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:49:20.585432+00:00
-- url     : https://prove2.me/submissions/bb59e02e-4678-471e-8a91-0421d87c4f94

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
namespace HlawkaHalfFarEta12CoverPart014
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ)) 0 (7/8 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (15/16 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-7/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-7/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-401063004159/40000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-21318799725459/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-30919434463777/310000000000000 : ℚ), (-230794070634223/9447500000000000 : ℚ), (-486134202282071/695000000000000 : ℚ)]
        pairSlope := ![(-9942639156723/19375000000000 : ℚ), (-11537273986007/47237500000000 : ℚ), (863471349467/542968750000 : ℚ)]
        pairLower := ![(-57/112 : ℚ), (-31/86 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-13/56 : ℚ), (-39/352 : ℚ), (443/512 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58979853551/10000000000000 : ℚ),(3686240847/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98698146877/2500000000000 : ℚ),(394792587509/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(636107849851/10000000000000 : ℚ),(159026962463/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(6578838969/2500000000000 : ℚ),(26315355877/10000000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-150168366353/16000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-7897841354491/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-488771949321/5000000000000 : ℚ), (-442536943265421/18895000000000000 : ℚ), (-61583341203393/86875000000000 : ℚ)]
        pairSlope := ![(-3896354553/7812500000 : ℚ), (-6869080140153/29523437500000 : ℚ), (2165770727881/1357421875000 : ℚ)]
        pairLower := ![(-57/112 : ℚ), (-31/86 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(-13/56 : ℚ), (-39/352 : ℚ), (443/512 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5363155941/1000000000000 : ℚ),(53631559411/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8974819721/250000000000 : ℚ),(358992788841/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(604468838561/10000000000000 : ℚ),(302234419281/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(23574112121/10000000000000 : ℚ),(11787056061/5000000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-637341767189/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-10359211048803/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-52590600831857/965000000000000 : ℚ), (-230794070634223/9447500000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
        pairSlope := ![(-22861343078427/60312500000000 : ℚ), (-11537273986007/47237500000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
        pairLower := ![(-101/224 : ℚ), (-31/86 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-55/336 : ℚ), (-39/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4686336523/2500000000000 : ℚ),(18745346093/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47959310411/2500000000000 : ℚ),(38367448329/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(582060414239/5000000000000 : ℚ),(1164120828479/10000000000000 : ℚ)⟩, ⟨(636107849851/10000000000000 : ℚ),(159026962463/2500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(6578838969/2500000000000 : ℚ),(26315355877/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-233625113817/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-150284302663/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-25540081638649/482500000000000 : ℚ), (-442536943265421/18895000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
        pairSlope := ![(-11022002658681/30156250000000 : ℚ), (-6869080140153/29523437500000 : ℚ), (4644215971429/2031250000000 : ℚ)]
        pairLower := ![(-101/224 : ℚ), (-31/86 : ℚ), (51/64 : ℚ)]
        pairUpper := ![(-55/336 : ℚ), (-39/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(521484629/312500000000 : ℚ),(16687508129/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85388808331/5000000000000 : ℚ),(170777616663/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1118669319889/10000000000000 : ℚ),(111866931989/1000000000000 : ℚ)⟩, ⟨(604468838561/10000000000000 : ℚ),(302234419281/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(23574112121/10000000000000 : ℚ),(11787056061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (29/32 : ℚ)
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-16216931/40000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (36529697601/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-77622552786337/5990000000000000 : ℚ), (1113179192783/652000000000000 : ℚ), (-246123699120393/310000000000000 : ℚ)]
        pairSlope := ![(-72135622797567/374375000000000 : ℚ), (-3820655422353/81500000000000 : ℚ), (2068754254379/1210937500000 : ℚ)]
        pairLower := ![(-109/328 : ℚ), (-25/136 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-1/14 : ℚ), (3/88 : ℚ), (113/128 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2384841/10000000000000 : ℚ),(1192421/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(676475881/10000000000000 : ℚ),(338237941/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(51073093797/1000000000000 : ℚ),(510730937971/10000000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1006951/3200000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (11221098119/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-36946117291189/2995000000000000 : ℚ), (1272911611513/815000000000000 : ℚ), (-49992369084797/62000000000000 : ℚ)]
        pairSlope := ![(-2734017434337/14975000000000 : ℚ), (-8783604532571/203750000000000 : ℚ), (519912627/302734375 : ℚ)]
        pairLower := ![(-109/328 : ℚ), (-25/136 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-1/14 : ℚ), (3/88 : ℚ), (113/128 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2877/16000000000 : ℚ),(899063/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255024957/5000000000000 : ℚ),(102009983/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(483358988527/10000000000000 : ℚ),(30209936783/625000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-9816221423/200000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (-149691894021/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-151648244938861/9530000000000000 : ℚ), (5854837342847/15830000000000000 : ℚ), (-117619789794569/150000000000000 : ℚ)]
        pairSlope := ![(-30255958006883/148906250000000 : ℚ), (-64252553739099/989375000000000 : ℚ), (992032545751/585937500000 : ℚ)]
        pairLower := ![(-75/224 : ℚ), (-35/172 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-23/272 : ℚ), (1/176 : ℚ), (7/8 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288712393/10000000000000 : ℚ),(144356197/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13860360557/10000000000000 : ℚ),(6930180279/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(65148703089/1250000000000 : ℚ),(521189624713/10000000000000 : ℚ)⟩, ⟨(33962286537/2500000000000 : ℚ),(135849146149/10000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6343064399/5000000000000 : ℚ),(12686128799/10000000000000 : ℚ)⟩, ⟨(1730397/2000000000000 : ℚ),(4325993/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-3330642431/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (-251264858867/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-144593007195771/9530000000000000 : ℚ), (1351200751889/3957500000000000 : ℚ), (-59711338325897/75000000000000 : ℚ)]
        pairSlope := ![(-1147707998451/5956250000000 : ℚ), (-7417062147297/123671875000000 : ℚ), (3987895786409/2343750000000 : ℚ)]
        pairLower := ![(-75/224 : ℚ), (-35/172 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-23/272 : ℚ), (1/176 : ℚ), (7/8 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(237903029/10000000000000 : ℚ),(23790303/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2855282487/2500000000000 : ℚ),(11421129949/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(246721177021/5000000000000 : ℚ),(493442354043/10000000000000 : ℚ)⟩, ⟨(125453820891/10000000000000 : ℚ),(31363455223/2500000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(175189103/156250000000 : ℚ),(11212102593/10000000000000 : ℚ)⟩, ⟨(6680979/10000000000000 : ℚ),(334049/500000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (29/32 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 0 (29/32 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-6705913799/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (588807264339/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4700188462233/271250000000000 : ℚ), (-64090816502607/30434000000000000 : ℚ), (-2171944042289/1617187500000 : ℚ)]
          pairSlope := ![(-2395336567059/13562500000000 : ℚ), (-139857744139619/2377656250000000 : ℚ), (3789131542289/1617187500000 : ℚ)]
          pairLower := ![(-367/1312 : ℚ), (-113/692 : ℚ), (1073/1280 : ℚ)]
          pairUpper := ![(-75/656 : ℚ), (-27/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(197232757/10000000000000 : ℚ),(98616379/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2725959557/2500000000000 : ℚ),(10903838229/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40094705869/1250000000000 : ℚ),(320757646953/10000000000000 : ℚ)⟩, ⟨(18748449229/2500000000000 : ℚ),(74993796917/10000000000000 : ℚ)⟩, ⟨(621086845771/1000000000000 : ℚ),(6210868457711/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(28643431457/10000000000000 : ℚ),(14321715729/5000000000000 : ℚ)⟩, ⟨(1500499943/10000000000000 : ℚ),(187562493/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-2259316469/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (196278198281/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17856304436511/1085000000000000 : ℚ), (-294599003454763/152170000000000000 : ℚ), (-2226483528487/1617187500000 : ℚ)]
          pairSlope := ![(-5642899182211/33906250000000 : ℚ), (-6396233094163/118882812500000 : ℚ), (3843671028487/1617187500000 : ℚ)]
          pairLower := ![(-367/1312 : ℚ), (-113/692 : ℚ), (1073/1280 : ℚ)]
          pairUpper := ![(-75/656 : ℚ), (-27/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80689873/5000000000000 : ℚ),(161379747/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1784347257/2000000000000 : ℚ),(4460868143/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12038534499/400000000000 : ℚ),(75240840619/2500000000000 : ℚ)⟩, ⟨(3424868997/500000000000 : ℚ),(68497379941/10000000000000 : ℚ)⟩, ⟨(769541121439/1250000000000 : ℚ),(6156328971513/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25699987733/10000000000000 : ℚ),(12849993867/5000000000000 : ℚ)⟩, ⟨(7967197/62500000000 : ℚ),(1274751521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-299231585823/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (6435442017153/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-139757259771/27920000000000 : ℚ), (2164474341781/4625000000000000 : ℚ), (-992997399634757/790000000000000 : ℚ)]
            pairSlope := ![(-2407179203531/27265625000000 : ℚ), (-12169951463769/1156250000000000 : ℚ), (138104237521/61718750000 : ℚ)]
            pairLower := ![(-515/2624 : ℚ), (-121/1384 : ℚ), (2173/2560 : ℚ)]
            pairUpper := ![(-83/1312 : ℚ), (3/88 : ℚ), (241/256 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8800928993/10000000000000 : ℚ),(4400464497/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119174852169/10000000000000 : ℚ),(11917485217/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61609428447/5000000000000 : ℚ),(24643771379/2000000000000 : ℚ)⟩, ⟨(1388203249/1000000000000 : ℚ),(13882032491/10000000000000 : ℚ)⟩, ⟨(6424115709251/10000000000000 : ℚ),(1606028927313/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(724435139/1250000000000 : ℚ),(5795481113/10000000000000 : ℚ)⟩, ⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(4247839636033/5000000000000 : ℚ),(8495679272067/10000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-108161760543/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (2301571639631/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16255155138573/3490000000000000 : ℚ), (950690355827/2312500000000000 : ℚ), (-38121225995501/29625000000000 : ℚ)]
            pairSlope := ![(-4449986407153/54531250000000 : ℚ), (-10816160563571/1156250000000000 : ℚ), (2098383609283/925781250000 : ℚ)]
            pairLower := ![(-515/2624 : ℚ), (-121/1384 : ℚ), (2173/2560 : ℚ)]
            pairUpper := ![(-83/1312 : ℚ), (3/88 : ℚ), (241/256 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7725840037/10000000000000 : ℚ),(3862920019/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10461689271/1000000000000 : ℚ),(104616892711/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(113584571877/10000000000000 : ℚ),(56792285939/5000000000000 : ℚ)⟩, ⟨(6144768487/5000000000000 : ℚ),(491581479/400000000000 : ℚ)⟩, ⟨(3185842834033/5000000000000 : ℚ),(6371685668067/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1262079511/2500000000000 : ℚ),(1009663609/2000000000000 : ℚ)⟩, ⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(8470069277349/10000000000000 : ℚ),(169401385547/200000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-585972399621/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (9825354061317/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3058833728493/1418000000000000 : ℚ), (2164474341781/4625000000000000 : ℚ), (-192694682867/125976562500 : ℚ)]
            pairSlope := ![(-3465955550471/55390625000000 : ℚ), (-12169951463769/1156250000000000 : ℚ), (318671245367/125976562500 : ℚ)]
            pairLower := ![(-901/5248 : ℚ), (-121/1384 : ℚ), (4733/5120 : ℚ)]
            pairUpper := ![(-3/82 : ℚ), (3/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(861724117/500000000000 : ℚ),(17234482341/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36390200227/2000000000000 : ℚ),(11371937571/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(85856583873/10000000000000 : ℚ),(42928291937/5000000000000 : ℚ)⟩, ⟨(1388203249/1000000000000 : ℚ),(13882032491/10000000000000 : ℚ)⟩, ⟨(8087972527797/10000000000000 : ℚ),(4043986263899/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-214461070149/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (3557945734959/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7042704757433/3545000000000000 : ℚ), (950690355827/2312500000000000 : ℚ), (-32996930937/20996093750 : ℚ)]
            pairSlope := ![(-3177343102307/55390625000000 : ℚ), (-10816160563571/1156250000000000 : ℚ), (53993024687/20996093750 : ℚ)]
            pairLower := ![(-901/5248 : ℚ), (-121/1384 : ℚ), (4733/5120 : ℚ)]
            pairUpper := ![(-3/82 : ℚ), (3/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7659323933/5000000000000 : ℚ),(15318647867/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80862403067/5000000000000 : ℚ),(32344961227/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2456745529/312500000000 : ℚ),(78615856929/10000000000000 : ℚ)⟩, ⟨(6144768487/5000000000000 : ℚ),(491581479/400000000000 : ℚ)⟩, ⟨(8056251111267/10000000000000 : ℚ),(2014062777817/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-42887830479/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (1893985450479/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-34769467226519/7103000000000000 : ℚ), (1417038608009/2286000000000000 : ℚ), (-224964292560967/190000000000000 : ℚ)]
          pairSlope := ![(-67692363817137/554921875000000 : ℚ), (-75430788725839/1428750000000000 : ℚ), (480378522233/222656250000 : ℚ)]
          pairLower := ![(-2813/10688 : ℚ), (-25/136 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-1/24 : ℚ), (1/86 : ℚ), (477/512 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1261406777/10000000000000 : ℚ),(630703389/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17536902319/5000000000000 : ℚ),(35073804639/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(272105847631/10000000000000 : ℚ),(17006615477/625000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-14954669181/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (653430156159/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-326550213611211/71030000000000000 : ℚ), (6502243710311/11430000000000000 : ℚ), (-28757023873809/23750000000000 : ℚ)]
          pairSlope := ![(-31680266564499/277460937500000 : ℚ), (-6931084005977/142875000000000 : ℚ), (1215214422949/556640625000 : ℚ)]
          pairLower := ![(-2813/10688 : ℚ), (-25/136 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-1/24 : ℚ), (1/86 : ℚ), (477/512 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(534095327/5000000000000 : ℚ),(213638131/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14850685367/5000000000000 : ℚ),(5940274147/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25453736231/1000000000000 : ℚ),(254537362311/10000000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-21311241303/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (1219388712273/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6344406904359549/656930000000000000 : ℚ), (-147477741283/33000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
            pairSlope := ![(-64662325212891/513226562500000 : ℚ), (-1659870409501/20625000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
            pairLower := ![(-5005/21376 : ℚ), (-25/136 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-59/672 : ℚ), (-1/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(626801213/10000000000000 : ℚ),(313400607/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22581272449/10000000000000 : ℚ),(451625449/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3100342379/156250000000 : ℚ),(198421912257/10000000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7020586563/5000000000000 : ℚ),(14041173127/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-7335452961/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (415279183891/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5965862997625051/656930000000000000 : ℚ), (-456184429903/110000000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
            pairSlope := ![(-120707769906969/1026453125000000 : ℚ), (-254947683707/3437500000000 : ℚ), (2280860701567/898437500000 : ℚ)]
            pairLower := ![(-5005/21376 : ℚ), (-25/136 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-59/672 : ℚ), (-1/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130990231/2500000000000 : ℚ),(20958437/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(943816327/500000000000 : ℚ),(18876326541/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(184528526067/10000000000000 : ℚ),(46132131517/2500000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3108261433/2500000000000 : ℚ),(12433045733/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-112516058749/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (1915306980633/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-671289687393153/1272610000000000000 : ℚ), (132027767057/553200000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-111464380149213/2485566406250000 : ℚ), (-4324135947343/216093750000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-6569/42752 : ℚ), (-29/272 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-1/84 : ℚ), (1/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8273239613/5000000000000 : ℚ),(16546479227/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177343238947/10000000000000 : ℚ),(44335809737/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7953817861/1250000000000 : ℚ),(63630542889/10000000000000 : ℚ)⟩, ⟨(11860651841/5000000000000 : ℚ),(23721303683/10000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-205744475297/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (3465228399061/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-612236952859597/1272610000000000000 : ℚ), (2944192134751/13830000000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-50755782786177/1242783203125000 : ℚ), (-386728278743/21609375000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-6569/42752 : ℚ), (-29/272 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-1/84 : ℚ), (1/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3674008487/2500000000000 : ℚ),(14696033949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6300415271/400000000000 : ℚ),(9844398861/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28970952509/5000000000000 : ℚ),(57941905019/10000000000000 : ℚ)⟩, ⟨(1325592461/625000000000 : ℚ),(21209479377/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-1109339957/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-37932788349/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-234873494572411/11745000000000000 : ℚ), (-129747115335823/24655000000000000 : ℚ), (-15559405691709/11679687500000 : ℚ)]
          pairSlope := ![(-34471952333917/183515625000000 : ℚ), (-33506732748863/385234375000000 : ℚ), (27239093191709/11679687500000 : ℚ)]
          pairLower := ![(-127/448 : ℚ), (-11/58 : ℚ), (1493/1792 : ℚ)]
          pairUpper := ![(-169/1336 : ℚ), (-97/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8156911/2500000000000 : ℚ),(6525529/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3512295217/10000000000000 : ℚ),(1756147609/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(332521253347/10000000000000 : ℚ),(83130313337/2500000000000 : ℚ)⟩, ⟨(112332304181/10000000000000 : ℚ),(56166152091/5000000000000 : ℚ)⟩, ⟨(1527175243153/2500000000000 : ℚ),(6108700972613/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37637144417/10000000000000 : ℚ),(18818572209/5000000000000 : ℚ)⟩, ⟨(1823881101/2500000000000 : ℚ),(1459104881/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-361504343/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-61152389111/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2234899741061579/117450000000000000 : ℚ), (-241362287007033/49310000000000000 : ℚ), (-173346945847/126953125000 : ℚ)]
          pairSlope := ![(-40661985657853/229394531250000 : ℚ), (-7734942603663/96308593750000 : ℚ), (300300070847/126953125000 : ℚ)]
          pairLower := ![(-127/448 : ℚ), (-11/58 : ℚ), (1493/1792 : ℚ)]
          pairUpper := ![(-169/1336 : ℚ), (-97/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25821737/10000000000000 : ℚ),(12910869/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55593081/200000000000 : ℚ),(2779654051/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(78052299583/2500000000000 : ℚ),(312209198333/10000000000000 : ℚ)⟩, ⟨(25842998987/2500000000000 : ℚ),(103371995949/10000000000000 : ℚ)⟩, ⟨(6053199068867/10000000000000 : ℚ),(1513299767217/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(8485172709/2500000000000 : ℚ),(33940690837/10000000000000 : ℚ)⟩, ⟨(159553001/250000000000 : ℚ),(6382120041/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-96260436669/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (3150998952759/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-64366208345707/10525000000000000 : ℚ), (99001261303/751250000000000 : ℚ), (-831083289220551/670000000000000 : ℚ)]
            pairSlope := ![(-1959361380459/20556640625000 : ℚ), (-4327456357609/187812500000000 : ℚ), (14520200240679/6542968750000 : ℚ)]
            pairLower := ![(-179/896 : ℚ), (-13/116 : ℚ), (3025/3584 : ℚ)]
            pairUpper := ![(-391/5344 : ℚ), (1/176 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44237333/156250000000 : ℚ),(2831189313/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29175916229/5000000000000 : ℚ),(58351832459/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(129262204273/10000000000000 : ℚ),(64631102137/5000000000000 : ℚ)⟩, ⟨(27140039807/10000000000000 : ℚ),(212031561/78125000000 : ℚ)⟩, ⟨(6326520514001/10000000000000 : ℚ),(3163260257001/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8582974681/10000000000000 : ℚ),(4291487341/5000000000000 : ℚ)⟩, ⟨(1730397/2000000000000 : ℚ),(4325993/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-34071610843/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (1103501430251/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1080545971030379/189450000000000000 : ℚ), (709298336919/6010000000000000 : ℚ), (-850601822340167/670000000000000 : ℚ)]
            pairSlope := ![(-65306236025681/740039062500000 : ℚ), (-7758113747329/375625000000000 : ℚ), (14704629053331/6542968750000 : ℚ)]
            pairLower := ![(-179/896 : ℚ), (-13/116 : ℚ), (3025/3584 : ℚ)]
            pairUpper := ![(-391/5344 : ℚ), (1/176 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2433686487/10000000000000 : ℚ),(304210811/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(626989449/125000000000 : ℚ),(50159155921/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59630549711/5000000000000 : ℚ),(119261099423/10000000000000 : ℚ)⟩, ⟨(2432678677/1000000000000 : ℚ),(24326786771/10000000000000 : ℚ)⟩, ⟨(6273108360093/10000000000000 : ℚ),(3136554180047/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1882753031/2500000000000 : ℚ),(60248097/80000000000 : ℚ)⟩, ⟨(6680979/10000000000000 : ℚ),(334049/500000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-248958321951/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (1146338998947/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20854764873697/6833750000000000 : ℚ), (99001261303/751250000000000 : ℚ), (-8321127234327/5458984375000 : ℚ)]
            pairSlope := ![(-14823869612267/213554687500000 : ℚ), (-4327456357609/187812500000000 : ℚ), (13780111609327/5458984375000 : ℚ)]
            pairLower := ![(-45/256 : ℚ), (-13/116 : ℚ), (6609/7168 : ℚ)]
            pairUpper := ![(-8/167 : ℚ), (1/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1464460717/2000000000000 : ℚ),(3661151793/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53071249951/5000000000000 : ℚ),(106142499903/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(27140039807/10000000000000 : ℚ),(212031561/78125000000 : ℚ)⟩, ⟨(4015706313619/5000000000000 : ℚ),(8031412627239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(547064443/2000000000000 : ℚ),(341915277/1250000000000 : ℚ)⟩, ⟨(1730397/2000000000000 : ℚ),(4325993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-89683735187/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (2042913196489/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15413400786451/5467000000000000 : ℚ), (709298336919/6010000000000000 : ℚ), (-1068612668814/682373046875 : ℚ)]
            pairSlope := ![(-13616065642567/213554687500000 : ℚ), (-7758113747329/375625000000000 : ℚ), (1750985715689/682373046875 : ℚ)]
            pairLower := ![(-45/256 : ℚ), (-13/116 : ℚ), (6609/7168 : ℚ)]
            pairUpper := ![(-8/167 : ℚ), (1/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6405981083/10000000000000 : ℚ),(1601495271/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92859690749/10000000000000 : ℚ),(371438763/40000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(2432678677/1000000000000 : ℚ),(24326786771/10000000000000 : ℚ)⟩, ⟨(7998873467783/10000000000000 : ℚ),(999859183473/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2349779813/10000000000000 : ℚ),(1174889907/5000000000000 : ℚ)⟩, ⟨(6680979/10000000000000 : ℚ),(334049/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1741802313/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (50394222927/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-86270656009813/11730000000000000 : ℚ), (-11593878761429/14277500000000000 : ℚ), (-2951559029927/2500000000000 : ℚ)]
          pairSlope := ![(-294830929027/2156250000000 : ℚ), (-1010143700406119/14277500000000000 : ℚ), (1177611085181/546875000000 : ℚ)]
          pairLower := ![(-1483/5440 : ℚ), (-35/172 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-31/544 : ℚ), (-2/173 : ℚ), (119/128 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25614739/5000000000000 : ℚ),(51229479/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(583266469/1250000000000 : ℚ),(4666131753/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(59840343007/2000000000000 : ℚ),(74800428759/2500000000000 : ℚ)⟩, ⟨(33962286537/2500000000000 : ℚ),(135849146149/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(546348251/1250000000000 : ℚ),(4370786009/10000000000000 : ℚ)⟩, ⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-572369039/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (16384674603/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3251993311331/469200000000000 : ℚ), (-21435401254159/28555000000000000 : ℚ), (-3018195529007/2500000000000 : ℚ)]
          pairSlope := ![(-138294386401/1078125000000 : ℚ), (-466450223796697/7138750000000000 : ℚ), (297883076877/136718750000 : ℚ)]
          pairLower := ![(-1483/5440 : ℚ), (-35/172 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-31/544 : ℚ), (-2/173 : ℚ), (119/128 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40883501/10000000000000 : ℚ),(20441751/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1861894841/5000000000000 : ℚ),(3723789683/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140188114783/5000000000000 : ℚ),(280376229567/10000000000000 : ℚ)⟩, ⟨(125453820891/10000000000000 : ℚ),(31363455223/2500000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(946864191/2500000000000 : ℚ),(757491353/2000000000000 : ℚ)⟩, ⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-670643/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (356850171/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-197243912566559/15070000000000000 : ℚ), (-538711693947237/69070000000000000 : ℚ), (-1346003957821/898437500000 : ℚ)]
            pairSlope := ![(-3414536717833/23546875000000 : ℚ), (-453656679250931/4316875000000000 : ℚ), (2244441457821/898437500000 : ℚ)]
            pairLower := ![(-2667/10880 : ℚ), (-35/172 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-29/272 : ℚ), (-121/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19723/10000000000000 : ℚ),(4931/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16520841/5000000000000 : ℚ),(33041683/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(224576404731/10000000000000 : ℚ),(56144101183/2500000000000 : ℚ)⟩, ⟨(33962286537/2500000000000 : ℚ),(135849146149/10000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11860651841/5000000000000 : ℚ),(23721303683/10000000000000 : ℚ)⟩, ⟨(1388203249/1000000000000 : ℚ),(13882032491/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-190523/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (501511373/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16932585146111/1370000000000000 : ℚ), (-251954968666913/34535000000000000 : ℚ), (-1382423201567/898437500000 : ℚ)]
            pairSlope := ![(-290733469787/2140625000000 : ℚ), (-841829108058563/8633750000000000 : ℚ), (2280860701567/898437500000 : ℚ)]
            pairLower := ![(-2667/10880 : ℚ), (-35/172 : ℚ), (233/256 : ℚ)]
            pairUpper := ![(-29/272 : ℚ), (-121/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13607/10000000000000 : ℚ),(1701/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22795971/10000000000000 : ℚ),(5698993/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(209331136297/10000000000000 : ℚ),(104665568149/5000000000000 : ℚ)⟩, ⟨(125453820891/10000000000000 : ℚ),(31363455223/2500000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1325592461/625000000000 : ℚ),(21209479377/10000000000000 : ℚ)⟩, ⟨(6144768487/5000000000000 : ℚ),(491581479/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-47841760623/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (5589324431811/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-45883474522761/29270000000000000 : ℚ), (-143239324717/392500000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-637878331413/11433593750000 : ℚ), (-1573768423073/49062500000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-3567/21760 : ℚ), (-1/8 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-1/34 : ℚ), (-2/173 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7035553031/10000000000000 : ℚ),(879444129/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25876501999/2500000000000 : ℚ),(103506007997/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37888672897/5000000000000 : ℚ),(15155469159/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-86107882753/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (1990695680127/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10528352044929/7317500000000000 : ℚ), (-258704245789/785000000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-1166404039797/22867187500000 : ℚ), (-226978741531/7850000000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-3567/21760 : ℚ), (-1/8 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-1/34 : ℚ), (-2/173 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1537640763/2500000000000 : ℚ),(6150563053/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45243083639/5000000000000 : ℚ),(90486167279/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8653297069/1250000000000 : ℚ),(69226376553/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-7/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-538492751011/40000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-25664613450651/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-13750887168963283/181790000000000000 : ℚ), (-388321081227/8750000000000 : ℚ), (-637466278031/1250000000000 : ℚ)]
        pairSlope := ![(-161102224362739/355058593750000 : ℚ), (-272622506727/859375000000 : ℚ), (2191532076451/1640625000000 : ℚ)]
        pairLower := ![(-339/688 : ℚ), (-11/28 : ℚ), (63/128 : ℚ)]
        pairUpper := ![(-271/1408 : ℚ), (-55/336 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79190110441/10000000000000 : ℚ),(39595055221/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7426103429/156250000000 : ℚ),(475270619457/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(739640027799/5000000000000 : ℚ),(1479280055599/10000000000000 : ℚ)⟩, ⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(92179125319/625000000000 : ℚ),(294973201021/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(58446690113/5000000000000 : ℚ),(116893380227/10000000000000 : ℚ)⟩, ⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1013644068511/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-9559829518811/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1918185989219811/25970000000000000 : ℚ), (-1500903285507/35000000000000 : ℚ), (-10283080891231/20000000000000 : ℚ)]
        pairSlope := ![(-89207536783541/202890625000000 : ℚ), (-1045347011337/3437500000000 : ℚ), (1458899058961/1093750000000 : ℚ)]
        pairLower := ![(-339/688 : ℚ), (-11/28 : ℚ), (63/128 : ℚ)]
        pairUpper := ![(-271/1408 : ℚ), (-55/336 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72403147749/10000000000000 : ℚ),(289612591/40000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2172688527/50000000000 : ℚ),(434537705401/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(44620145959/312500000000 : ℚ),(1427844670689/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(355876329927/2500000000000 : ℚ),(1423505319709/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(107648566069/10000000000000 : ℚ),(10764856607/1000000000000 : ℚ)⟩, ⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
    )
    (.split 0 (29/32 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-20160894079/8000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-8936206633593/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-532235810278231/17900000000000000 : ℚ), (-334348140209633/7697500000000000 : ℚ), (-585260814329/507812500000 : ℚ)]
          pairSlope := ![(-163403673596889/559375000000000 : ℚ), (-29969142807051/96218750000000 : ℚ), (1093073314329/507812500000 : ℚ)]
          pairLower := ![(-223/544 : ℚ), (-127/328 : ℚ), (191/256 : ℚ)]
          pairUpper := ![(-39/352 : ℚ), (-55/336 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14824186821/10000000000000 : ℚ),(7412093411/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165485308029/10000000000000 : ℚ),(16548530803/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(900131792223/10000000000000 : ℚ),(28129118507/312500000000 : ℚ)⟩, ⟨(771632779611/10000000000000 : ℚ),(192908194903/2500000000000 : ℚ)⟩, ⟨(2267316714177/5000000000000 : ℚ),(906926685671/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6578838969/2500000000000 : ℚ),(26315355877/10000000000000 : ℚ)⟩, ⟨(75485443791/10000000000000 : ℚ),(4717840237/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-36790821289/16000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-3226953410989/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-512934540689319/17900000000000000 : ℚ), (-161450652517181/3848750000000000 : ℚ), (-748057688939/634765625000 : ℚ)]
          pairSlope := ![(-156575749109351/559375000000000 : ℚ), (-1121529005877/3758544921875 : ℚ), (1382823313939/634765625000 : ℚ)]
          pairLower := ![(-223/544 : ℚ), (-127/328 : ℚ), (191/256 : ℚ)]
          pairUpper := ![(-39/352 : ℚ), (-55/336 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1313957903/1000000000000 : ℚ),(13139579031/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(146679700499/10000000000000 : ℚ),(293359401/20000000000 : ℚ)⟩]
          lowerPowers := ![⟨(430438791647/5000000000000 : ℚ),(172175516659/2000000000000 : ℚ)⟩, ⟨(735880275751/10000000000000 : ℚ),(91985034469/1250000000000 : ℚ)⟩, ⟨(4468706744243/10000000000000 : ℚ),(1117176686061/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(23574112121/10000000000000 : ℚ),(11787056061/5000000000000 : ℚ)⟩, ⟨(68954780967/10000000000000 : ℚ),(8619347621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-208907110743/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-14138855346591/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1223587180197659/28570000000000000 : ℚ), (-39773015429/777343750000 : ℚ), (-476544405627/406250000000 : ℚ)]
          pairSlope := ![(-4678543075921/13950195312500 : ℚ), (-20802106795589/62187500000000 : ℚ), (882794405627/406250000000 : ℚ)]
          pairLower := ![(-587/1376 : ℚ), (-11/28 : ℚ), (121/160 : ℚ)]
          pairUpper := ![(-101/704 : ℚ), (-25/136 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30721633931/10000000000000 : ℚ),(7680408483/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130915327283/5000000000000 : ℚ),(261830654567/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(50121389947/500000000000 : ℚ),(1002427798941/10000000000000 : ℚ)⟩, ⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13217871887/2500000000000 : ℚ),(52871487549/10000000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-386405711003/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-1035009554359/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3552384403626961/85710000000000000 : ℚ), (-12318121483419/248750000000000 : ℚ), (-1462254956489/1218750000000 : ℚ)]
          pairSlope := ![(-21584068071533/66960937500000 : ℚ), (-79847624431281/248750000000000 : ℚ), (2681004956489/1218750000000 : ℚ)]
          pairLower := ![(-587/1376 : ℚ), (-11/28 : ℚ), (121/160 : ℚ)]
          pairUpper := ![(-101/704 : ℚ), (-25/136 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27600407927/10000000000000 : ℚ),(3450050991/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58807361043/2500000000000 : ℚ),(235229444173/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(240156360797/2500000000000 : ℚ),(960625443189/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2998741173/625000000000 : ℚ),(47979858769/10000000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (29/32 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-23099955939/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (-1282864306329/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-338077062712119/28510000000000000 : ℚ), (-29778800919301/29650000000000000 : ℚ), (-73483890510967/137500000000000 : ℚ)]
          pairSlope := ![(-3902840301063/22273437500000 : ℚ), (-157330974981159/1853125000000000 : ℚ), (358012200661/268554687500 : ℚ)]
          pairLower := ![(-169/544 : ℚ), (-149/656 : ℚ), (141/256 : ℚ)]
          pairUpper := ![(-51/704 : ℚ), (-1/84 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679410467/10000000000000 : ℚ),(169852617/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23756746413/10000000000000 : ℚ),(11878373207/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42577197617/1000000000000 : ℚ),(425771976171/10000000000000 : ℚ)⟩, ⟨(182794261789/10000000000000 : ℚ),(18279426179/1000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(835590119/1000000000000 : ℚ),(8355901191/10000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-7963015001/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (-437549212309/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-32093941587879/2851000000000000 : ℚ), (-27677055759021/29650000000000000 : ℚ), (-26940785283801/50000000000000 : ℚ)]
          pairSlope := ![(-73728452217211/445468750000000 : ℚ), (-73049816074977/926562500000000 : ℚ), (129923224813/97656250000 : ℚ)]
          pairLower := ![(-169/544 : ℚ), (-149/656 : ℚ), (141/256 : ℚ)]
          pairUpper := ![(-51/704 : ℚ), (-1/84 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17774587/312500000000 : ℚ),(113757357/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19888600559/10000000000000 : ℚ),(248607507/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(401597928063/10000000000000 : ℚ),(3137483813/78125000000 : ℚ)⟩, ⟨(21217132711/1250000000000 : ℚ),(169737061689/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(732813011/1000000000000 : ℚ),(7328130111/10000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-38507/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (813143259/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-272389771284703/57930000000000000 : ℚ), (-29778800919301/29650000000000000 : ℚ), (-1442481996559823/1850000000000000 : ℚ)]
          pairSlope := ![(-5928155023307/45257812500000 : ℚ), (-157330974981159/1853125000000000 : ℚ), (377870938224/225830078125 : ℚ)]
          pairLower := ![(-607/2176 : ℚ), (-149/656 : ℚ), (679/1024 : ℚ)]
          pairUpper := ![(-13/352 : ℚ), (-1/84 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5661/10000000000000 : ℚ),(2831/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(470569/312500000000 : ℚ),(15058209/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(159184385209/5000000000000 : ℚ),(318368770419/10000000000000 : ℚ)⟩, ⟨(182794261789/10000000000000 : ℚ),(18279426179/1000000000000 : ℚ)⟩, ⟨(412238472887/1250000000000 : ℚ),(3297907783097/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-53449/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (223333583/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-85453724994393/19310000000000000 : ℚ), (-27677055759021/29650000000000000 : ℚ), (-1464113771722559/1850000000000000 : ℚ)]
          pairSlope := ![(-1159133022531/9428710937500 : ℚ), (-73049816074977/926562500000000 : ℚ), (1518277836063/903320312500 : ℚ)]
          pairLower := ![(-607/2176 : ℚ), (-149/656 : ℚ), (679/1024 : ℚ)]
          pairUpper := ![(-13/352 : ℚ), (-1/84 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477/1250000000000 : ℚ),(3817/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5075763/5000000000000 : ℚ),(10151527/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(74670138833/2500000000000 : ℚ),(298680555333/10000000000000 : ℚ)⟩, ⟨(21217132711/1250000000000 : ℚ),(169737061689/10000000000000 : ℚ)⟩, ⟨(1615425755813/5000000000000 : ℚ),(3230851511627/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-86598608321/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (-2947983281703/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2236175052593643/139430000000000000 : ℚ), (-5266762786799/1930000000000000 : ℚ), (-8358322606871/15000000000000 : ℚ)]
          pairSlope := ![(-52980727347889/272324218750000 : ℚ), (-2298485075089/24125000000000 : ℚ), (447194335723/328125000000 : ℚ)]
          pairLower := ![(-441/1376 : ℚ), (-13/56 : ℚ), (91/160 : ℚ)]
          pairUpper := ![(-127/1408 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254701789/1000000000000 : ℚ),(2547017891/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27296141497/5000000000000 : ℚ),(10918456599/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(231571135057/5000000000000 : ℚ),(92628454023/2000000000000 : ℚ)⟩, ⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(2179153414617/10000000000000 : ℚ),(1089576707309/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7551146271/5000000000000 : ℚ),(15102292543/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-30591802609/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (-1030383686739/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2129505143713621/139430000000000000 : ℚ), (-1227666004533/482500000000000 : ℚ), (-2108124775961/3750000000000 : ℚ)]
          pairSlope := ![(-200616746174097/1089296875000000 : ℚ), (-10687131262227/120625000000000 : ℚ), (178619825791/131250000000 : ℚ)]
          pairLower := ![(-441/1376 : ℚ), (-13/56 : ℚ), (91/160 : ℚ)]
          pairUpper := ![(-127/1408 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(546282189/2500000000000 : ℚ),(2185128757/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11708905531/2500000000000 : ℚ),(374684977/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13672736667/312500000000 : ℚ),(87505514669/2000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(2118526381713/10000000000000 : ℚ),(1059263190857/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2678137851/2000000000000 : ℚ),(1673836157/1250000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-9035224627/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (-28415690757/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-294857437573991/35267500000000000 : ℚ), (-5266762786799/1930000000000000 : ℚ), (-856647641095517/1070000000000000 : ℚ)]
          pairSlope := ![(-33397577052103/220421875000000 : ℚ), (-2298485075089/24125000000000 : ℚ), (709713563429/417968750000 : ℚ)]
          pairLower := ![(-1603/5504 : ℚ), (-13/56 : ℚ), (433/640 : ℚ)]
          pairUpper := ![(-41/704 : ℚ), (-1/34 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(265741899/10000000000000 : ℚ),(2657419/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13155412387/10000000000000 : ℚ),(3288853097/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(89418786323/2500000000000 : ℚ),(357675145293/10000000000000 : ℚ)⟩, ⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(870505258793/2500000000000 : ℚ),(3482021035173/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4635218737/10000000000000 : ℚ),(2317609369/5000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-3060947299/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (-238119480203/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-557411414229987/70535000000000000 : ℚ), (-1227666004533/482500000000000 : ℚ), (-869873800489529/1070000000000000 : ℚ)]
          pairSlope := ![(-78579348280213/551054687500000 : ℚ), (-10687131262227/120625000000000 : ℚ), (570550507093/334375000000 : ℚ)]
          pairLower := ![(-1603/5504 : ℚ), (-13/56 : ℚ), (433/640 : ℚ)]
          pairUpper := ![(-41/704 : ℚ), (-1/34 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218639091/10000000000000 : ℚ),(54659773/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169118949/156250000000 : ℚ),(10823612737/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(67256074079/2000000000000 : ℚ),(84070092599/2500000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(3414654648287/10000000000000 : ℚ),(106707957759/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(4020969633/10000000000000 : ℚ),(2010484817/5000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (29/32 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (29/32 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-30127947631/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (60656001471/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1487861945283/705400000000000 : ℚ), (-22988714241719/27100000000000000 : ℚ), (-714230251340313/635000000000000 : ℚ)]
          pairSlope := ![(-279663531881/2755468750000 : ℚ), (-486390725375709/6775000000000000 : ℚ), (1296627785893/620117187500 : ℚ)]
          pairLower := ![(-269/1088 : ℚ), (-137/668 : ℚ), (817/1024 : ℚ)]
          pairUpper := ![(-29/1376 : ℚ), (-1/84 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177223221/2000000000000 : ℚ),(443058053/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14040741081/5000000000000 : ℚ),(28081482163/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(229843982749/10000000000000 : ℚ),(919375931/40000000000 : ℚ)⟩, ⟨(138755140857/10000000000000 : ℚ),(69377570429/5000000000000 : ℚ)⟩, ⟨(5434876373767/10000000000000 : ℚ),(679359546721/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(297992149/10000000000000 : ℚ),(5959843/200000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-10436916207/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (519752081739/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-34748421557769/17635000000000000 : ℚ), (-5315097954381/6775000000000000 : ℚ), (-729721798913183/635000000000000 : ℚ)]
          pairSlope := ![(-10433194439303/110218750000000 : ℚ), (-224687532171627/3387500000000000 : ℚ), (131084633839/62011718750 : ℚ)]
          pairLower := ![(-269/1088 : ℚ), (-137/668 : ℚ), (817/1024 : ℚ)]
          pairUpper := ![(-29/1376 : ℚ), (-1/84 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(745494013/10000000000000 : ℚ),(372747007/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(738284207/312500000000 : ℚ),(189000757/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21433313077/1000000000000 : ℚ),(214333130771/10000000000000 : ℚ)⟩, ⟨(4005865003/312500000000 : ℚ),(128187680097/10000000000000 : ℚ)⟩, ⟨(5373852906321/10000000000000 : ℚ),(2686926453161/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9827743/400000000000 : ℚ),(30711697/1250000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-3660648847/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (1107989950707/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18948200523037/3330000000000000 : ℚ), (-521991381091421/65815000000000000 : ℚ), (-1489377067921/1010742187500 : ℚ)]
            pairSlope := ![(-1300997320363/13007812500000 : ℚ), (-437371884832617/4113437500000000 : ℚ), (2500119255421/1010742187500 : ℚ)]
            pairLower := ![(-469/2176 : ℚ), (-137/668 : ℚ), (1841/2048 : ℚ)]
            pairUpper := ![(-1/16 : ℚ), (-59/672 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538330711/10000000000000 : ℚ),(67291339/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1025916621/500000000000 : ℚ),(20518332421/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39666846741/2500000000000 : ℚ),(31733477393/2000000000000 : ℚ)⟩, ⟨(138755140857/10000000000000 : ℚ),(69377570429/5000000000000 : ℚ)⟩, ⟨(3749940372289/5000000000000 : ℚ),(7499880744579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(7020586563/5000000000000 : ℚ),(14041173127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-6282356077/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (75255820101/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17694874559383/3330000000000000 : ℚ), (-976874231405013/131630000000000000 : ℚ), (-764614115909/505371093750 : ℚ)]
            pairSlope := ![(-2415106390277/26015625000000 : ℚ), (-101487875678637/1028359375000000 : ℚ), (1269985209659/505371093750 : ℚ)]
            pairLower := ![(-469/2176 : ℚ), (-137/668 : ℚ), (1841/2048 : ℚ)]
            pairUpper := ![(-1/16 : ℚ), (-59/672 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224369859/5000000000000 : ℚ),(448739719/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17103595477/10000000000000 : ℚ),(8551797739/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146947894281/10000000000000 : ℚ),(73473947141/5000000000000 : ℚ)⟩, ⟨(4005865003/312500000000 : ℚ),(128187680097/10000000000000 : ℚ)⟩, ⟨(7460029580681/10000000000000 : ℚ),(3730014790341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3108261433/2500000000000 : ℚ),(12433045733/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-539785011357/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (9330349704309/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(20325651339601/55350000000000000 : ℚ), (-12344575333533/32150000000000000 : ℚ), (-281175520831/188964843750 : ℚ)]
            pairSlope := ![(-3358458178123/108105468750000 : ℚ), (-131769911860629/4018750000000000 : ℚ), (470140364581/188964843750 : ℚ)]
            pairLower := ![(-593/4352 : ℚ), (-169/1336 : ℚ), (3709/4096 : ℚ)]
            pairUpper := ![(1/86 : ℚ), (-1/84 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(992251859/625000000000 : ℚ),(3175205949/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172784253783/10000000000000 : ℚ),(21598031723/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(230015807/50000000000 : ℚ),(46003161401/10000000000000 : ℚ)⟩, ⟨(37637144417/10000000000000 : ℚ),(18818572209/5000000000000 : ℚ)⟩, ⟨(3824649088547/5000000000000 : ℚ),(1529859635419/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-197256728799/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (134942490419/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(91828470651379/276750000000000000 : ℚ), (-11154915716083/32150000000000000 : ℚ), (-721871338853/472412109375 : ℚ)]
            pairSlope := ![(-30403508634749/1081054687500000 : ℚ), (-59425436504217/2009375000000000 : ℚ), (1194283448228/472412109375 : ℚ)]
            pairLower := ![(-593/4352 : ℚ), (-169/1336 : ℚ), (3709/4096 : ℚ)]
            pairUpper := ![(1/86 : ℚ), (-1/84 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14089766341/10000000000000 : ℚ),(7044883171/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19167967389/1250000000000 : ℚ),(153343739113/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8327908867/2000000000000 : ℚ),(2602471521/625000000000 : ℚ)⟩, ⟨(8485172709/2500000000000 : ℚ),(33940690837/10000000000000 : ℚ)⟩, ⟨(7611433103543/10000000000000 : ℚ),(951429137943/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-476058779/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (-22268258451/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6108916864294983/756665000000000000 : ℚ), (-4610204271/361328125000 : ℚ), (-3588196559268519/3385000000000000 : ℚ)]
            pairSlope := ![(-349247919370757/2955722656250000 : ℚ), (-1580046010903/11562500000000 : ℚ), (2665687994781/1322265625000 : ℚ)]
            pairLower := ![(-2567/11072 : ℚ), (-149/656 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(-431/5632 : ℚ), (-75/656 : ℚ), (4647/5120 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14001727/10000000000000 : ℚ),(218777/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030937891/5000000000000 : ℚ),(2061875783/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7728575049/400000000000 : ℚ),(96607188113/5000000000000 : ℚ)⟩, ⟨(182794261789/10000000000000 : ℚ),(18279426179/1000000000000 : ℚ)⟩, ⟨(1006318529023/2000000000000 : ℚ),(1257898161279/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4844729003/5000000000000 : ℚ),(9689458007/10000000000000 : ℚ)⟩, ⟨(28643431457/10000000000000 : ℚ),(14321715729/5000000000000 : ℚ)⟩, ⟨(962160079987/1250000000000 : ℚ),(7697280639897/10000000000000 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-152723421/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (-35341187189/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1638063371488031/216190000000000000 : ℚ), (-8900981454309/740000000000000 : ℚ), (-114440105587627/105781250000000 : ℚ)]
            pairSlope := ![(-46508273656383/422246093750000 : ℚ), (-1181104006431/9250000000000 : ℚ), (2692066017539/1322265625000 : ℚ)]
            pairLower := ![(-2567/11072 : ℚ), (-149/656 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(-431/5632 : ℚ), (-75/656 : ℚ), (4647/5120 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5454407/5000000000000 : ℚ),(2181763/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1606417599/10000000000000 : ℚ),(1004011/6250000000 : ℚ)⟩]
            lowerPowers := ![⟨(89798572137/5000000000000 : ℚ),(7183885771/400000000000 : ℚ)⟩, ⟨(21217132711/1250000000000 : ℚ),(169737061689/10000000000000 : ℚ)⟩, ⟨(198719960533/400000000000 : ℚ),(2483999506663/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8520993147/10000000000000 : ℚ),(2130248287/2500000000000 : ℚ)⟩, ⟨(25699987733/10000000000000 : ℚ),(12849993867/5000000000000 : ℚ)⟩, ⟨(478754064429/625000000000 : ℚ),(1532013006173/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-179250076101/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (4660746831783/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10594233799703/182795000000000000 : ℚ), (-492074709897/290000000000000 : ℚ), (-1393549339550937/1270000000000000 : ℚ)]
            pairSlope := ![(-11657777316823/285617187500000 : ℚ), (-453038132673/9062500000000 : ℚ), (2553376716179/1240234375000 : ℚ)]
            pairLower := ![(-3355/22144 : ℚ), (-193/1312 : ℚ), (809/1024 : ℚ)]
            pairUpper := ![(-1/704 : ℚ), (-3/82 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(263603053/500000000000 : ℚ),(5272061061/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43155063257/5000000000000 : ℚ),(17262025303/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12252040263/2000000000000 : ℚ),(15315050329/2500000000000 : ℚ)⟩, ⟨(56569635407/10000000000000 : ℚ),(3535602213/625000000000 : ℚ)⟩, ⟨(5292381290061/10000000000000 : ℚ),(2646190645031/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40981/2000000000000 : ℚ),(102453/5000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-64180692867/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (1651126576847/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19282069530099/365590000000000000 : ℚ), (-1125554597189/725000000000000 : ℚ), (-711563059208797/635000000000000 : ℚ)]
            pairSlope := ![(-53040533622527/1428085937500000 : ℚ), (-1030749964353/22656250000000 : ℚ), (2580203775331/1240234375000 : ℚ)]
            pairLower := ![(-3355/22144 : ℚ), (-193/1312 : ℚ), (809/1024 : ℚ)]
            pairUpper := ![(-1/704 : ℚ), (-3/82 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4584335203/10000000000000 : ℚ),(1146083801/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37525604019/5000000000000 : ℚ),(75051208039/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3484016953/625000000000 : ℚ),(55744271249/10000000000000 : ℚ)⟩, ⟨(51400169767/10000000000000 : ℚ),(6425021221/1250000000000 : ℚ)⟩, ⟨(2615191873327/5000000000000 : ℚ),(1046076749331/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14763/1000000000000 : ℚ),(147631/10000000000000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-3115515457/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (1001022908607/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-109968484340799/38783000000000000 : ℚ), (-4610204271/361328125000 : ℚ), (-1627377213757/1123046875000 : ℚ)]
            pairSlope := ![(-235864186298103/3029921875000000 : ℚ), (-1580046010903/11562500000000 : ℚ), (2750424088757/1123046875000 : ℚ)]
            pairLower := ![(-4375/22144 : ℚ), (-149/656 : ℚ), (909/1024 : ℚ)]
            pairUpper := ![(-27/704 : ℚ), (-75/656 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114541009/2500000000000 : ℚ),(458164037/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1853746127/1000000000000 : ℚ),(18537461271/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3920120167/312500000000 : ℚ),(25088769069/2000000000000 : ℚ)⟩, ⟨(182794261789/10000000000000 : ℚ),(18279426179/1000000000000 : ℚ)⟩, ⟨(3624787955621/5000000000000 : ℚ),(7249575911243/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1500499943/10000000000000 : ℚ),(187562493/1250000000000 : ℚ)⟩, ⟨(28643431457/10000000000000 : ℚ),(14321715729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-5330863591/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (67787789179/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1019278354238993/387830000000000000 : ℚ), (-8900981454309/740000000000000 : ℚ), (-334085955119/224609375000 : ℚ)]
            pairSlope := ![(-27212702470503/378740234375000 : ℚ), (-1181104006431/9250000000000 : ℚ), (558695330119/224609375000 : ℚ)]
            pairLower := ![(-4375/22144 : ℚ), (-149/656 : ℚ), (909/1024 : ℚ)]
            pairUpper := ![(-27/704 : ℚ), (-75/656 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380775969/10000000000000 : ℚ),(38077597/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7703157861/5000000000000 : ℚ),(15406315723/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14459240141/1250000000000 : ℚ),(115673921129/10000000000000 : ℚ)⟩, ⟨(21217132711/1250000000000 : ℚ),(169737061689/10000000000000 : ℚ)⟩, ⟨(1801630837351/2500000000000 : ℚ),(1441304669881/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7967197/62500000000 : ℚ),(1274751521/10000000000000 : ℚ)⟩, ⟨(25699987733/10000000000000 : ℚ),(12849993867/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-103516037273/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (9086810598603/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(599210569674197/748090000000000000 : ℚ), (-492074709897/290000000000000 : ℚ), (-15379841334/10498046875 : ℚ)]
            pairSlope := ![(-14825297581193/730556640625000 : ℚ), (-453038132673/9062500000000 : ℚ), (25877888209/10498046875 : ℚ)]
            pairLower := ![(-5291/44288 : ℚ), (-193/1312 : ℚ), (1833/2048 : ℚ)]
            pairUpper := ![(3/88 : ℚ), (-3/82 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475717083/312500000000 : ℚ),(15222946657/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21034283793/1250000000000 : ℚ),(33654854069/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4031712771/1250000000000 : ℚ),(32253702169/10000000000000 : ℚ)⟩, ⟨(56569635407/10000000000000 : ℚ),(3535602213/625000000000 : ℚ)⟩, ⟨(7412211179099/10000000000000 : ℚ),(74122111791/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-188995216281/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (3282951353077/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(535345407253709/748090000000000000 : ℚ), (-1125554597189/725000000000000 : ℚ), (-789487346081/524902343750 : ℚ)]
            pairSlope := ![(-10687588768307/584445312500000 : ℚ), (-1030749964353/22656250000000 : ℚ), (1314389689831/524902343750 : ℚ)]
            pairLower := ![(-5291/44288 : ℚ), (-193/1312 : ℚ), (1833/2048 : ℚ)]
            pairUpper := ![(3/88 : ℚ), (-3/82 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210932161/156250000000 : ℚ),(2699931661/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149225061503/10000000000000 : ℚ),(1165820793/78125000000 : ℚ)⟩]
            lowerPowers := ![⟨(5800589761/2000000000000 : ℚ),(14501474403/5000000000000 : ℚ)⟩, ⟨(51400169767/10000000000000 : ℚ),(6425021221/1250000000000 : ℚ)⟩, ⟨(7371220620337/10000000000000 : ℚ),(3685610310169/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-699156307/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (5672964573/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2531756528040671/525195000000000000 : ℚ), (-787406596021/320000000000000 : ℚ), (-866888846241859/765000000000000 : ℚ)]
          pairSlope := ![(-62051864911937/512885742187500 : ℚ), (-2756915006881/32000000000000 : ℚ), (1255119440743/597656250000 : ℚ)]
          pairLower := ![(-721/2752 : ℚ), (-37/170 : ℚ), (1027/1280 : ℚ)]
          pairUpper := ![(-229/5536 : ℚ), (-1/34 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20563419/10000000000000 : ℚ),(1028171/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2626372487/10000000000000 : ℚ),(328296561/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(268766078653/10000000000000 : ℚ),(134383039327/5000000000000 : ℚ)⟩, ⟨(162904307209/10000000000000 : ℚ),(16290430721/1000000000000 : ℚ)⟩, ⟨(5517893064067/10000000000000 : ℚ),(1379473266017/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1840459997/10000000000000 : ℚ),(920229999/5000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-225896941/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (45338375159/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1188608179174189/262597500000000000 : ℚ), (-731995718571/320000000000000 : ℚ), (-885805754965787/765000000000000 : ℚ)]
          pairSlope := ![(-92907993671531/820617187500000 : ℚ), (-2555629357407/32000000000000 : ℚ), (2538076257751/1195312500000 : ℚ)]
          pairLower := ![(-721/2752 : ℚ), (-37/170 : ℚ), (1027/1280 : ℚ)]
          pairUpper := ![(-229/5536 : ℚ), (-1/34 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8067747/5000000000000 : ℚ),(3227099/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030417617/5000000000000 : ℚ),(412167047/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(50271146771/2000000000000 : ℚ),(7854866683/312500000000 : ℚ)⟩, ⟨(75472756441/5000000000000 : ℚ),(150945512883/10000000000000 : ℚ)⟩, ⟨(109149386507/200000000000 : ℚ),(5457469325351/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(62779571/400000000000 : ℚ),(392372319/2500000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-392523/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (-254686707/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13176230885534177/1383650000000000000 : ℚ), (-8299809327641/755000000000000 : ℚ), (-730566893191/494140625000 : ℚ)]
            pairSlope := ![(-674531035079853/5404882812500000 : ℚ), (-2366111059959/18875000000000 : ℚ), (1224707518191/494140625000 : ℚ)]
            pairLower := ![(-1281/5504 : ℚ), (-37/170 : ℚ), (2307/2560 : ℚ)]
            pairUpper := ![(-121/1384 : ℚ), (-29/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11543/10000000000000 : ℚ),(1443/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11791051/5000000000000 : ℚ),(23582103/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12201997159/625000000000 : ℚ),(39046390909/2000000000000 : ℚ)⟩, ⟨(162904307209/10000000000000 : ℚ),(16290430721/1000000000000 : ℚ)⟩, ⟨(7550584963617/10000000000000 : ℚ),(3775292481809/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1388203249/1000000000000 : ℚ),(13882032491/10000000000000 : ℚ)⟩, ⟨(11860651841/5000000000000 : ℚ),(23721303683/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-22083/16000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (-354399353/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12386610413851117/1383650000000000000 : ℚ), (-15609093472443/1510000000000000 : ℚ), (-34098117831/22460937500 : ℚ)]
            pairSlope := ![(-39337874970133/337805175781250 : ℚ), (-1102756284801/9437500000000 : ℚ), (56559055331/22460937500 : ℚ)]
            pairLower := ![(-1281/5504 : ℚ), (-37/170 : ℚ), (2307/2560 : ℚ)]
            pairUpper := ![(-121/1384 : ℚ), (-29/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1577/2000000000000 : ℚ),(3943/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16109061/10000000000000 : ℚ),(8054531/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90753721239/5000000000000 : ℚ),(181507442479/10000000000000 : ℚ)⟩, ⟨(75472756441/5000000000000 : ℚ),(150945512883/10000000000000 : ℚ)⟩, ⟨(1502280313087/2000000000000 : ℚ),(1877850391359/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(6144768487/5000000000000 : ℚ),(491581479/400000000000 : ℚ)⟩, ⟨(1325592461/625000000000 : ℚ),(21209479377/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-229703233293/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (1089686336967/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7859260659611/15587500000000000 : ℚ), (-443824495601/370000000000000 : ℚ), (-1378891235103/923828125000 : ℚ)]
            pairSlope := ![(-10746352650221/243554687500000 : ℚ), (-800597040571/18500000000000 : ℚ), (2302719360103/923828125000 : ℚ)]
            pairLower := ![(-39/256 : ℚ), (-47/340 : ℚ), (4647/5120 : ℚ)]
            pairUpper := ![(-2/173 : ℚ), (-1/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(844497181/1250000000000 : ℚ),(6755977449/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25224220763/2500000000000 : ℚ),(100896883053/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(47826779779/10000000000000 : ℚ),(2391338989/500000000000 : ℚ)⟩, ⟨(962160079987/1250000000000 : ℚ),(7697280639897/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-660992811/640000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (1939058684387/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14329016930323/31175000000000000 : ℚ), (-202169008693/185000000000000 : ℚ), (-283221368827/184765625000 : ℚ)]
            pairSlope := ![(-2445637759331/60888671875000 : ℚ), (-726018767491/18500000000000 : ℚ), (467986993827/184765625000 : ℚ)]
            pairLower := ![(-39/256 : ℚ), (-47/340 : ℚ), (4647/5120 : ℚ)]
            pairUpper := ![(-2/173 : ℚ), (-1/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236068861/400000000000 : ℚ),(2950860763/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22034757777/2500000000000 : ℚ),(88139031109/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(21660680267/5000000000000 : ℚ),(8664272107/2000000000000 : ℚ)⟩, ⟨(478754064429/625000000000 : ℚ),(1532013006173/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-26380302969/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (-278946292779/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6339971948919373/484650000000000000 : ℚ), (-11357935552151/760000000000000 : ℚ), (-1520124088982299/1407187500000000 : ℚ)]
            pairSlope := ![(-69936285042811/473291015625000 : ℚ), (-182651221089421/1235000000000000 : ℚ), (4483133507041/2198730468750 : ℚ)]
            pairLower := ![(-467/1856 : ℚ), (-13/56 : ℚ), (251/320 : ℚ)]
            pairUpper := ![(-1163/11264 : ℚ), (-169/1336 : ℚ), (6523/7168 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(387945631/5000000000000 : ℚ),(775891263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12914180221/5000000000000 : ℚ),(25828360443/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(120493899017/5000000000000 : ℚ),(48197559607/2000000000000 : ℚ)⟩, ⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(5190558696351/10000000000000 : ℚ),(162204959261/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(4350358953/2000000000000 : ℚ),(10875897383/5000000000000 : ℚ)⟩, ⟨(37637144417/10000000000000 : ℚ),(18818572209/5000000000000 : ℚ)⟩, ⟨(7752349271803/10000000000000 : ℚ),(1938087317951/2500000000000 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-9116205333/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (-476875181343/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5989996418844331/484650000000000000 : ℚ), (-10732836966919/760000000000000 : ℚ), (-24831120081667457/22515000000000000 : ℚ)]
            pairSlope := ![(-16389000222793/118322753906250 : ℚ), (-13154787109933/95000000000000 : ℚ), (9057920013163/4397460937500 : ℚ)]
            pairLower := ![(-467/1856 : ℚ), (-13/56 : ℚ), (251/320 : ℚ)]
            pairUpper := ![(-1163/11264 : ℚ), (-169/1336 : ℚ), (6523/7168 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(325578761/5000000000000 : ℚ),(651157523/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10838072303/5000000000000 : ℚ),(21676144607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11246101613/500000000000 : ℚ),(224922032261/10000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(5127908812433/10000000000000 : ℚ),(2563954406217/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2427165909/1250000000000 : ℚ),(19417327273/10000000000000 : ℚ)⟩, ⟨(8485172709/2500000000000 : ℚ),(33940690837/10000000000000 : ℚ)⟩, ⟨(7715885959051/10000000000000 : ℚ),(1928971489763/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-54870334471/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (2211817202307/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-85935985741201/58680000000000000 : ℚ), (-5924416500469/2428750000000000 : ℚ), (-44661111464411/40000000000000 : ℚ)]
            pairSlope := ![(-26491724925479/458437500000000 : ℚ), (-6877016041091/121437500000000 : ℚ), (5201076349/2500000000 : ℚ)]
            pairLower := ![(-631/3712 : ℚ), (-17/112 : ℚ), (511/640 : ℚ)]
            pairUpper := ![(-37/1408 : ℚ), (-8/167 : ℚ), (821/896 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322766673/2000000000000 : ℚ),(806916683/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2047978891/500000000000 : ℚ),(40959577821/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41793405617/5000000000000 : ℚ),(16717362247/2000000000000 : ℚ)⟩, ⟨(12312703521/2000000000000 : ℚ),(30781758803/5000000000000 : ℚ)⟩, ⟨(1089131944703/2000000000000 : ℚ),(1361414930879/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(540651593/10000000000000 : ℚ),(270325797/5000000000000 : ℚ)⟩, ⟨(547064443/2000000000000 : ℚ),(341915277/1250000000000 : ℚ)⟩, ⟨(1579519143323/2000000000000 : ℚ),(987199464577/1250000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-19220376347/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (153314527553/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-78955627188707/58680000000000000 : ℚ), (-21763867073899/9715000000000000 : ℚ), (-6022247544258227/5280000000000000 : ℚ)]
            pairSlope := ![(-4851915376649/91687500000000 : ℚ), (-627468008321/12143750000000 : ℚ), (3469814449129/1650000000000 : ℚ)]
            pairLower := ![(-631/3712 : ℚ), (-17/112 : ℚ), (511/640 : ℚ)]
            pairUpper := ![(-37/1408 : ℚ), (-8/167 : ℚ), (821/896 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1372884023/10000000000000 : ℚ),(171610503/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34844210807/10000000000000 : ℚ),(4355526351/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7649954061/1000000000000 : ℚ),(76499540611/10000000000000 : ℚ)⟩, ⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(1076942565631/2000000000000 : ℚ),(1346178207039/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(90142051/2000000000000 : ℚ),(28169391/625000000000 : ℚ)⟩, ⟨(2349779813/10000000000000 : ℚ),(1174889907/5000000000000 : ℚ)⟩, ⟨(786315172039/1000000000000 : ℚ),(7863151720391/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-1844417/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (-9294059907/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25607097920089/3872500000000000 : ℚ), (-11357935552151/760000000000000 : ℚ), (-524272967399/359375000000 : ℚ)]
            pairSlope := ![(-12897121121863/121015625000000 : ℚ), (-182651221089421/1235000000000000 : ℚ), (883647967399/359375000000 : ℚ)]
            pairLower := ![(-819/3712 : ℚ), (-13/56 : ℚ), (571/640 : ℚ)]
            pairUpper := ![(-97/1408 : ℚ), (-169/1336 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67809/2500000000000 : ℚ),(271237/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8605611/500000000000 : ℚ),(172112221/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21126863939/1250000000000 : ℚ),(169014911513/10000000000000 : ℚ)⟩, ⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(3674528048901/5000000000000 : ℚ),(7349056097803/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1823881101/2500000000000 : ℚ),(1459104881/2000000000000 : ℚ)⟩, ⟨(37637144417/10000000000000 : ℚ),(18818572209/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-2750143/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (-2742276251/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11979406290057/1936250000000000 : ℚ), (-10732836966919/760000000000000 : ℚ), (-1614618214601/1078125000000 : ℚ)]
            pairSlope := ![(-2397799375059/24203125000000 : ℚ), (-13154787109933/95000000000000 : ℚ), (2692743214601/1078125000000 : ℚ)]
            pairLower := ![(-819/3712 : ℚ), (-13/56 : ℚ), (571/640 : ℚ)]
            pairUpper := ![(-97/1408 : ℚ), (-169/1336 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(196437/10000000000000 : ℚ),(98219/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3116223/250000000000 : ℚ),(124648921/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7835718463/500000000000 : ℚ),(156714369261/10000000000000 : ℚ)⟩, ⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(3653628392699/5000000000000 : ℚ),(7307256785399/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(159553001/250000000000 : ℚ),(6382120041/10000000000000 : ℚ)⟩, ⟨(8485172709/2500000000000 : ℚ),(33940690837/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-220439061397/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (5309023427343/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(470462608757/2396200000000000 : ℚ), (-5924416500469/2428750000000000 : ℚ), (-495235119299/335937500000 : ℚ)]
            pairSlope := ![(-16100886308089/468007812500000 : ℚ), (-6877016041091/121437500000000 : ℚ), (831172619299/335937500000 : ℚ)]
            pairLower := ![(-1047/7424 : ℚ), (-17/112 : ℚ), (1151/1280 : ℚ)]
            pairUpper := ![(1/176 : ℚ), (-8/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1620875451/2500000000000 : ℚ),(1296700361/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49157624327/5000000000000 : ℚ),(19663049731/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6310206227/1250000000000 : ℚ),(50481649817/10000000000000 : ℚ)⟩, ⟨(12312703521/2000000000000 : ℚ),(30781758803/5000000000000 : ℚ)⟩, ⟨(3753241071051/5000000000000 : ℚ),(7506482142103/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1730397/2000000000000 : ℚ),(4325993/5000000000000 : ℚ)⟩, ⟨(547064443/2000000000000 : ℚ),(341915277/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-79231359799/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (1888004392989/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1065755408753/5990500000000000 : ℚ), (-21763867073899/9715000000000000 : ℚ), (-762734972891/503906250000 : ℚ)]
            pairSlope := ![(-2919821211131/93601562500000 : ℚ), (-627468008321/12143750000000 : ℚ), (1266641222891/503906250000 : ℚ)]
            pairLower := ![(-1047/7424 : ℚ), (-17/112 : ℚ), (1151/1280 : ℚ)]
            pairUpper := ![(1/176 : ℚ), (-8/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5659382841/10000000000000 : ℚ),(2829691421/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85818381499/10000000000000 : ℚ),(171636763/20000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11442975931/2500000000000 : ℚ),(1830876149/400000000000 : ℚ)⟩, ⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(7466717554217/10000000000000 : ℚ),(3733358777109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6680979/10000000000000 : ℚ),(334049/500000000000 : ℚ)⟩, ⟨(2349779813/10000000000000 : ℚ),(1174889907/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![15/16,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![7/8,0,-5/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![15/16,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![7/8,0,-5/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![15/16,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart014
end

section
namespace HlawkaHalfFarEta12CoverPart017
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ)) 0 (1/4 : ℚ)) 1 (1/4 : ℚ)) 1 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (5/16 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-183225110324169/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (365882829649947/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5495399521327/160000000000000 : ℚ), (-9100707193461049/7810000000000000 : ℚ), (-145280064518033/120000000000000 : ℚ)]
            pairSlope := ![(6078545141039/20000000000000 : ℚ), (52027119811417/24406250000000 : ℚ), (2049057919819/937500000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (281/337 : ℚ), (107/128 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (29/32 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2694486916531/5000000000000 : ℚ),(5388973833063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1323360929/1953125000 : ℚ),(6775607956481/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(6164094408549/10000000000000 : ℚ),(123281888171/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-74586804426467/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (29473304846579/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2651276201467/80000000000000 : ℚ), (-1162931244730811/976250000000000 : ℚ), (-148625445680287/120000000000000 : ℚ)]
            pairSlope := ![(582811266247/2000000000000 : ℚ), (526248658703019/244062500000000 : ℚ), (2074156731257/937500000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (281/337 : ℚ), (107/128 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (29/32 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5327628887603/10000000000000 : ℚ),(1331907221901/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3349239187111/5000000000000 : ℚ),(6698478374223/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(122182207607/200000000000 : ℚ),(6109110380351/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-200653526797509/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (387425632962213/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15068112214613/162500000000000 : ℚ), (-9100707193461049/7810000000000000 : ℚ), (-43395023374901/32500000000000 : ℚ)]
            pairSlope := ![(2535954781899/5078125000000 : ℚ), (52027119811417/24406250000000 : ℚ), (294851769523/126953125000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (281/337 : ℚ), (449/512 : ℚ)]
            pairUpper := ![(57/112 : ℚ), (29/32 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1475393579393/2500000000000 : ℚ),(5901574317573/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7174548758559/10000000000000 : ℚ),(44840929741/62500000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(7015138117849/10000000000000 : ℚ),(140302762357/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-81819077886893/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (31261220689391/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7377916084509/81250000000000 : ℚ), (-1162931244730811/976250000000000 : ℚ), (-33355320785221/24375000000000 : ℚ)]
            pairSlope := ![(9853160669821/20312500000000 : ℚ), (526248658703019/244062500000000 : ℚ), (896976901501/380859375000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (281/337 : ℚ), (449/512 : ℚ)]
            pairUpper := ![(57/112 : ℚ), (29/32 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2922109924531/5000000000000 : ℚ),(5844219849063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(444051430247/625000000000 : ℚ),(7104822883953/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(6969233973957/10000000000000 : ℚ),(3484616986979/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-172898169399531/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (14110381499859/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-40038043174169/909375000000000 : ℚ), (-384271210336263/370000000000000 : ℚ), (-6677765982171837/5395000000000000 : ℚ)]
          pairSlope := ![(5419050746713/14208984375000 : ℚ), (22938337313879/11562500000000 : ℚ), (18710969722319/8429687500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (134/169 : ℚ), (1063/1280 : ℚ)]
          pairUpper := ![(1963/4064 : ℚ), (7/8 : ℚ), (213/224 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1017048055291/2000000000000 : ℚ),(635655034557/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102071625433/156250000000 : ℚ),(6532584027713/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1336068921121/2500000000000 : ℚ),(1068855136897/2000000000000 : ℚ)⟩, ⟨(756977392317/1250000000000 : ℚ),(6055819138537/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1401876710639/10000000000000 : ℚ),(17523458883/125000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(8728814813153/10000000000000 : ℚ),(4364407406577/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-70307367554813/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (28385660543911/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-622227940342309/14550000000000000 : ℚ), (-588002504840717/555000000000000 : ℚ), (-6834612222831773/5395000000000000 : ℚ)]
          pairSlope := ![(83752634555483/227343750000000 : ℚ), (4341208072201/2167968750000 : ℚ), (189492405837/84296875000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (134/169 : ℚ), (1063/1280 : ℚ)]
          pairUpper := ![(1963/4064 : ℚ), (7/8 : ℚ), (213/224 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2510977412671/5000000000000 : ℚ),(5021954825343/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1612821621813/2500000000000 : ℚ),(6451286487253/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(5282624701817/10000000000000 : ℚ),(2641312350909/5000000000000 : ℚ)⟩, ⟨(239993263941/400000000000 : ℚ),(2999915799263/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(675893321539/5000000000000 : ℚ),(1351786643079/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(69654927741/80000000000 : ℚ),(4353432983813/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-167211572152799/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (69081853055643/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3352758194797/94375000000000 : ℚ), (-2229054477660947/1950000000000000 : ℚ), (-10969225890439/10000000000000 : ℚ)]
            pairSlope := ![(924180748481/2949218750000 : ℚ), (256721740667329/121875000000000 : ℚ), (32129725313/15625000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (19/23 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(215/512 : ℚ), (101/112 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4917987416257/10000000000000 : ℚ),(2458993708129/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3198233937761/5000000000000 : ℚ),(6396467875523/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(119398689751/200000000000 : ℚ),(5969934487551/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60039209357/625000000000 : ℚ),(960627349713/10000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-67952870688119/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (138884974505167/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-51807690515589/1510000000000000 : ℚ), (-2277912429728093/1950000000000000 : ℚ), (-15682333788831/14000000000000 : ℚ)]
            pairSlope := ![(88699477289/294921875000 : ℚ), (32447608213937/15234375000000 : ℚ), (284073914569/136718750000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (19/23 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(215/512 : ℚ), (101/112 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4853776477721/10000000000000 : ℚ),(2426888238861/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3156476693299/5000000000000 : ℚ),(6312953386599/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(184786770433/312500000000 : ℚ),(5913176653857/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(91984228911/1000000000000 : ℚ),(919842289111/10000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-37686823405597/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (372398123121579/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1264066554329891/11941250000000000 : ℚ), (-2229054477660947/1950000000000000 : ℚ), (-286933761773403/230000000000000 : ℚ)]
            pairSlope := ![(200643542767611/373164062500000 : ℚ), (256721740667329/121875000000000 : ℚ), (2000637345657/898437500000 : ℚ)]
            pairLower := ![(949/4064 : ℚ), (19/23 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(135/256 : ℚ), (101/112 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2771089956293/5000000000000 : ℚ),(5542179912587/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862032692411/1250000000000 : ℚ),(6896261539289/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7879592839/400000000000 : ℚ),(12311863811/625000000000 : ℚ)⟩, ⟨(119398689751/200000000000 : ℚ),(5969934487551/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-15349420933159/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (30013714353601/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1984931287538029/19106000000000000 : ℚ), (-2277912429728093/1950000000000000 : ℚ), (-293702213195659/230000000000000 : ℚ)]
            pairSlope := ![(195292608272651/373164062500000 : ℚ), (32447608213937/15234375000000 : ℚ), (1013122740051/449218750000 : ℚ)]
            pairLower := ![(949/4064 : ℚ), (19/23 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(135/256 : ℚ), (101/112 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1096387209511/2000000000000 : ℚ),(1370484011889/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6821298716727/10000000000000 : ℚ),(852662339591/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91586068283/5000000000000 : ℚ),(183172136567/10000000000000 : ℚ)⟩, ⟨(184786770433/312500000000 : ℚ),(5913176653857/10000000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-160454121985851/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (336553323508629/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-874269565423/18750000000000 : ℚ), (-9465501409473027/9334000000000000 : ℚ), (-4172694937576369/3670000000000000 : ℚ)]
          pairSlope := ![(942606942733/2343750000000 : ℚ), (9122573756614491/4667000000000000 : ℚ), (1511166919411/716796875000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (127/162 : ℚ), (507/640 : ℚ)]
          pairUpper := ![(1139/2272 : ℚ), (293/337 : ℚ), (479/512 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(943847776387/2000000000000 : ℚ),(294952430121/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6232468953863/10000000000000 : ℚ),(779058619233/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(133283248471/250000000000 : ℚ),(5331329938841/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1549928171253/10000000000000 : ℚ),(774964085627/5000000000000 : ℚ)⟩, ⟨(1713491093141/2500000000000 : ℚ),(1370792874513/2000000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-65156926314603/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (135220767464123/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-77565643734641/1710000000000000 : ℚ), (-12064639383178103/11667500000000000 : ℚ), (-426421745768349/367000000000000 : ℚ)]
          pairSlope := ![(5198910563027/13359375000000 : ℚ), (23010032602185147/11667500000000000 : ℚ), (1528145360417/716796875000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (127/162 : ℚ), (507/640 : ℚ)]
          pairUpper := ![(1139/2272 : ℚ), (293/337 : ℚ), (479/512 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4654066165327/10000000000000 : ℚ),(290879135333/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(768299815137/1250000000000 : ℚ),(6146398521097/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(1053918323797/2000000000000 : ℚ),(2634795809493/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9358308531/62500000000 : ℚ),(1497329364961/10000000000000 : ℚ)⟩, ⟨(6806184671359/10000000000000 : ℚ),(10634663549/15625000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/16 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 1 (1/16 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 1 (1/32 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-217846246426633/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (408007547154801/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-88934293256239/527500000000000 : ℚ), (-71530019246187077/56697500000000000 : ℚ), (-9845648817790129/7202500000000000 : ℚ)]
            pairSlope := ![(22350878433689/32968750000000 : ℚ), (3967133291712591/1771796875000000 : ℚ), (33154130939699/14067382812500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (601/689 : ℚ), (3177/3584 : ℚ)]
            pairUpper := ![(471/832 : ℚ), (647/704 : ℚ), (1351/1408 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3203621270979/5000000000000 : ℚ),(6407242541959/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7555695317681/10000000000000 : ℚ),(3777847658841/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1382926729751/2000000000000 : ℚ),(1728658412189/2500000000000 : ℚ)⟩, ⟨(7221923393839/10000000000000 : ℚ),(90274042423/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(537976712809/2500000000000 : ℚ),(2151906851237/10000000000000 : ℚ)⟩, ⟨(7961508775213/10000000000000 : ℚ),(3980754387607/5000000000000 : ℚ)⟩, ⟨(8944215910187/10000000000000 : ℚ),(2236053977547/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-88964969927999/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (164860629548197/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-35155660937321/211000000000000 : ℚ), (-58583543508289901/45358000000000000 : ℚ), (-40379002816049419/28810000000000000 : ℚ)]
            pairSlope := ![(1367749315543/2060546875000 : ℚ), (8036904889985829/3543593750000000 : ℚ), (134536472670061/56269531250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (601/689 : ℚ), (3177/3584 : ℚ)]
            pairUpper := ![(471/832 : ℚ), (647/704 : ℚ), (1351/1408 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6354640709141/10000000000000 : ℚ),(3177320354571/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7493664979463/10000000000000 : ℚ),(936708122433/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(171688792587/250000000000 : ℚ),(6867551703481/10000000000000 : ℚ)⟩, ⟨(7178526997591/10000000000000 : ℚ),(897315874699/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(83662018521/400000000000 : ℚ),(1045775231513/5000000000000 : ℚ)⟩, ⟨(7927969290231/10000000000000 : ℚ),(990996161279/1250000000000 : ℚ)⟩, ⟨(1115719239423/1250000000000 : ℚ),(1785150783077/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-233620824894351/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (426368075058423/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-263144339536869/950000000000000 : ℚ), (-4214303334090879/3192500000000000 : ℚ), (-7122211816184637/5045000000000000 : ℚ)]
            pairSlope := ![(26661685048453/29687500000000 : ℚ), (7354019300084457/3192500000000000 : ℚ), (118454140392511/49267578125000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (613/689 : ℚ), (6465/7168 : ℚ)]
            pairUpper := ![(33/52 : ℚ), (41/44 : ℚ), (85/88 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1374240146437/2000000000000 : ℚ),(3435600366093/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3947852546837/5000000000000 : ℚ),(315828203747/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7293758542679/10000000000000 : ℚ),(182343963567/250000000000 : ℚ)⟩, ⟨(3783819772117/5000000000000 : ℚ),(1513527908847/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(732349886399/2500000000000 : ℚ),(2929399545597/10000000000000 : ℚ)⟩, ⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩, ⟨(9106005003877/10000000000000 : ℚ),(4553002501939/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-95530655455827/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (172502616045507/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-131114515369451/475000000000000 : ℚ), (-4318032519775343/3192500000000000 : ℚ), (-2922680443164449/2018000000000000 : ℚ)]
            pairSlope := ![(13154273695797/14843750000000 : ℚ), (1863839723553951/798125000000000 : ℚ), (120238900091079/49267578125000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (613/689 : ℚ), (6465/7168 : ℚ)]
            pairUpper := ![(33/52 : ℚ), (41/44 : ℚ), (85/88 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6823618246843/10000000000000 : ℚ),(1705904561711/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1960257000517/2500000000000 : ℚ),(7841028002069/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7251259453699/10000000000000 : ℚ),(72512594537/100000000000 : ℚ)⟩, ⟨(7528682189863/10000000000000 : ℚ),(941085273733/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2863545839493/10000000000000 : ℚ),(1431772919747/5000000000000 : ℚ)⟩, ⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩, ⟨(909022634689/1000000000000 : ℚ),(9090226346891/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-211449442681247/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (80084516542803/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25490528869901/147500000000000 : ℚ), (-27715046417832617/22126000000000000 : ℚ), (-1521047745380053/1150000000000000 : ℚ)]
            pairSlope := ![(6374300879023/9218750000000 : ℚ), (3082466538427489/1382875000000000 : ℚ), (5186810486803/2246093750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (293/337 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(129/224 : ℚ), (631/688 : ℚ), (2683/2816 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6219101255329/10000000000000 : ℚ),(621910125533/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3707616506611/5000000000000 : ℚ),(7415233013223/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1713491093141/2500000000000 : ℚ),(1370792874513/2000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2253837332761/10000000000000 : ℚ),(1126918666381/5000000000000 : ℚ)⟩, ⟨(7917544021459/10000000000000 : ℚ),(395877201073/500000000000 : ℚ)⟩, ⟨(877541491937/1000000000000 : ℚ),(8775414919371/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-86304969756303/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (6468262196319/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5041075747953/29500000000000 : ℚ), (-221638724885327/172859375000000 : ℚ), (-389648823099943/287500000000000 : ℚ)]
            pairSlope := ![(12490334967201/18437500000000 : ℚ), (195120704102913/86429687500000 : ℚ), (328673900852/140380859375 : ℚ)]
            pairLower := ![(5/16 : ℚ), (293/337 : ℚ), (223/256 : ℚ)]
            pairUpper := ![(129/224 : ℚ), (631/688 : ℚ), (2683/2816 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6164640696877/10000000000000 : ℚ),(3082320348439/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3675148975181/5000000000000 : ℚ),(7350297950363/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6806184671359/10000000000000 : ℚ),(10634663549/15625000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(274062532099/1250000000000 : ℚ),(2192500256793/10000000000000 : ℚ)⟩, ⟨(7883381298799/10000000000000 : ℚ),(19708453247/25000000000 : ℚ)⟩, ⟨(8754212027787/10000000000000 : ℚ),(2188553006947/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-227905409685029/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (419770392883533/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-37380551149781/132500000000000 : ℚ), (-1634925045373309/1246000000000000 : ℚ), (-425619555039791/310000000000000 : ℚ)]
            pairSlope := ![(1885410975693/2070312500000 : ℚ), (3574246762746857/1557500000000000 : ℚ), (18600701938973/7871093750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (299/337 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(9/14 : ℚ), (40/43 : ℚ), (169/176 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1675775071213/2500000000000 : ℚ),(6703100284853/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7773525794139/10000000000000 : ℚ),(388676289707/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1809887100789/2500000000000 : ℚ),(7239548403157/10000000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3033256096507/10000000000000 : ℚ),(758314024127/2500000000000 : ℚ)⟩, ⟨(32133437069/39062500000 : ℚ),(1645231977933/2000000000000 : ℚ)⟩, ⟨(4481051174743/5000000000000 : ℚ),(8962102349487/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-18630162023261/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (169755403971659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-149062449247343/530000000000000 : ℚ), (-2093725758855027/1557500000000000 : ℚ), (-8728453406529/6200000000000 : ℚ)]
            pairSlope := ![(14890188827647/16562500000000 : ℚ), (2898479997261159/1246000000000000 : ℚ), (9435734346137/3935546875000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (299/337 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(9/14 : ℚ), (40/43 : ℚ), (169/176 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332681464701/500000000000 : ℚ),(6653629294021/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241129835187/312500000000 : ℚ),(1543230945197/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3598185464629/5000000000000 : ℚ),(7196370929259/10000000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩, ⟨(8196467540003/10000000000000 : ℚ),(2049116885001/2500000000000 : ℚ)⟩, ⟨(8943934317873/10000000000000 : ℚ),(4471967158937/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-197867929953583/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (76806083767347/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-799393854490661/4897500000000000 : ℚ), (-747246436706909/651600000000000 : ℚ), (-1345352799248179/1016875000000000 : ℚ)]
          pairSlope := ![(40450554894131/61218750000000 : ℚ), (536821505806729/254531250000000 : ℚ), (3671234789439/1588867187500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (283/338 : ℚ), (2219/2560 : ℚ)]
          pairUpper := ![(4499/8128 : ℚ), (157/176 : ℚ), (429/448 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5819644998633/10000000000000 : ℚ),(2909822499317/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3555837211451/5000000000000 : ℚ),(7111674422903/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3095410771299/5000000000000 : ℚ),(6190821542599/10000000000000 : ℚ)⟩, ⟨(6797931901099/10000000000000 : ℚ),(67979319011/100000000000 : ℚ)⟩]
          upperPowers := ![⟨(253143755181/1250000000000 : ℚ),(2025150041449/10000000000000 : ℚ)⟩, ⟨(3672948701161/5000000000000 : ℚ),(7345897402323/10000000000000 : ℚ)⟩, ⟨(8895780352207/10000000000000 : ℚ),(555986272013/625000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-16132465906611/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (154896205270037/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-63152930954249/391800000000000 : ℚ), (-994341823901/848437500000 : ℚ), (-882294684401279/650800000000000 : ℚ)]
          pairSlope := ![(9893112733801/15304687500000 : ℚ), (723750332990971/339375000000000 : ℚ), (297781259923/127109375000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (283/338 : ℚ), (2219/2560 : ℚ)]
          pairUpper := ![(4499/8128 : ℚ), (157/176 : ℚ), (429/448 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1152318993329/2000000000000 : ℚ),(2880797483323/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7040736603183/10000000000000 : ℚ),(440046037699/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6136090720631/10000000000000 : ℚ),(767011340079/1250000000000 : ℚ)⟩, ⟨(421844794039/625000000000 : ℚ),(53996133637/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(1966137199309/10000000000000 : ℚ),(196613719931/1000000000000 : ℚ)⟩, ⟨(3652028953369/5000000000000 : ℚ),(7304057906739/10000000000000 : ℚ)⟩, ⟨(4438262852037/5000000000000 : ℚ),(355061028163/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-215708208513171/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (405481678077033/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-59838454424131/221250000000000 : ℚ), (-1498964667769177/1230000000000000 : ℚ), (-19519695267230591/14215000000000000 : ℚ)]
          pairSlope := ![(2439239455903/2765625000000 : ℚ), (336859406703391/153750000000000 : ℚ), (1640889674116/694091796875 : ℚ)]
          pairLower := ![(13/32 : ℚ), (581/676 : ℚ), (4531/5120 : ℚ)]
          pairUpper := ![(317/508 : ℚ), (10/11 : ℚ), (27/28 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1268871814783/2000000000000 : ℚ),(1586089768479/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7508919964389/10000000000000 : ℚ),(750891996439/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3321922397083/5000000000000 : ℚ),(6643844794167/10000000000000 : ℚ)⟩, ⟨(7189440159301/10000000000000 : ℚ),(3594720079651/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(559832336923/2000000000000 : ℚ),(349895210577/1250000000000 : ℚ)⟩, ⟨(386553628633/500000000000 : ℚ),(7731072572661/10000000000000 : ℚ)⟩, ⟨(1812948528801/2000000000000 : ℚ),(4532371322003/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-17615148155379/16000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (32762019598913/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-595990129975307/2212500000000000 : ℚ), (-4600791271903121/3690000000000000 : ℚ), (-20015359781291931/14215000000000000 : ℚ)]
          pairSlope := ![(15034584763511/17285156250000 : ℚ), (2045998490831581/922500000000000 : ℚ), (13318424388241/5552734375000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (581/676 : ℚ), (4531/5120 : ℚ)]
          pairUpper := ![(317/508 : ℚ), (10/11 : ℚ), (27/28 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1258224868241/2000000000000 : ℚ),(3145562170603/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7445913545207/10000000000000 : ℚ),(930739193151/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(6593726819991/10000000000000 : ℚ),(824215852499/1250000000000 : ℚ)⟩, ⟨(3572821199531/5000000000000 : ℚ),(7145642399063/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2733932339843/10000000000000 : ℚ),(683483084961/2500000000000 : ℚ)⟩, ⟨(153886354483/200000000000 : ℚ),(7694317724151/10000000000000 : ℚ)⟩, ⟨(361930978181/400000000000 : ℚ),(4524137227263/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-192779814693363/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (377782720396101/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33600272594637/238750000000000 : ℚ), (-3303424057162183/2670000000000000 : ℚ), (-1162757816940967/968750000000000 : ℚ)]
            pairSlope := ![(549110009691/932617187500 : ℚ), (11535390926689/5214843750000 : ℚ), (131525927511209/60546875000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (139/161 : ℚ), (753/896 : ℚ)]
            pairUpper := ![(511/1024 : ℚ), (205/224 : ℚ), (647/704 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5669994549803/10000000000000 : ℚ),(1417498637451/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6995976303631/10000000000000 : ℚ),(437248518977/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3362637870373/5000000000000 : ℚ),(6725275740747/10000000000000 : ℚ)⟩, ⟨(195418120203/312500000000 : ℚ),(6253379846497/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(306165705913/2000000000000 : ℚ),(765414264783/5000000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩, ⟨(7961508775213/10000000000000 : ℚ),(3980754387607/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-78550217642187/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (152302743374309/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-26455909444013/191000000000000 : ℚ), (-67613968215797/53400000000000 : ℚ), (-951456218925857/775000000000000 : ℚ)]
            pairSlope := ![(1070371663249/1865234375000 : ℚ), (37377508079597/16687500000000 : ℚ), (26622275468481/12109375000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (139/161 : ℚ), (753/896 : ℚ)]
            pairUpper := ![(511/1024 : ℚ), (205/224 : ℚ), (647/704 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5610729831583/10000000000000 : ℚ),(175335307237/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6922851971559/10000000000000 : ℚ),(173071299289/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6676049399889/10000000000000 : ℚ),(667604939989/1000000000000 : ℚ)⟩, ⟨(3099625051983/5000000000000 : ℚ),(6199250103967/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(739269176649/5000000000000 : ℚ),(1478538353299/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩, ⟨(7927969290231/10000000000000 : ℚ),(990996161279/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-211115564854731/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (400024373031063/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1897054017/7812500000 : ℚ), (-38957024531699/30000000000000 : ℚ), (-3475362285765493/2746000000000000 : ℚ)]
            pairSlope := ![(63590958413/78125000000 : ℚ), (2137581223127/937500000000 : ℚ), (3762829080703/1676025390625 : ℚ)]
            pairLower := ![(13/32 : ℚ), (142/161 : ℚ), (1545/1792 : ℚ)]
            pairUpper := ![(37/64 : ℚ), (13/14 : ℚ), (41/44 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1241856263851/2000000000000 : ℚ),(776160164907/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3703929379917/5000000000000 : ℚ),(1481571751967/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3562203031351/5000000000000 : ℚ),(7124406062703/10000000000000 : ℚ)⟩, ⟨(3350150335457/5000000000000 : ℚ),(1340060134183/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩, ⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-86166172968803/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (161541014640599/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2654165816017/11000000000000 : ℚ), (-39903879358673/30000000000000 : ℚ), (-2223878751352429/1716250000000000 : ℚ)]
            pairSlope := ![(1376137839711/1718750000000 : ℚ), (34662233328149/15000000000000 : ℚ), (24395862552369/10726562500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (142/161 : ℚ), (1545/1792 : ℚ)]
            pairUpper := ![(37/64 : ℚ), (13/14 : ℚ), (41/44 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6154726640627/10000000000000 : ℚ),(1538681660157/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3671386696377/5000000000000 : ℚ),(1468554678551/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(176995325489/250000000000 : ℚ),(7079813019561/10000000000000 : ℚ)⟩, ⟨(665079889099/1000000000000 : ℚ),(6650798890991/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩, ⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-219774438744507/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (410277642251823/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-270078857021091/955000000000000 : ℚ), (-265005739583761/210000000000000 : ℚ), (-19680838555213343/14635000000000000 : ℚ)]
          pairSlope := ![(43911545273/47750000000 : ℚ), (8402374274467/3750000000000 : ℚ), (26672038567867/11433593750000 : ℚ)]
          pairLower := ![(3233/8128 : ℚ), (139/161 : ℚ), (3155/3584 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (13/14 : ℚ), (21/22 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6463954080719/10000000000000 : ℚ),(80799426009/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3798867057887/5000000000000 : ℚ),(303909364631/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(414905727911/5000000000000 : ℚ),(829811455823/10000000000000 : ℚ)⟩, ⟨(3362637870373/5000000000000 : ℚ),(6725275740747/10000000000000 : ℚ)⟩, ⟨(3543844712653/5000000000000 : ℚ),(7087689425307/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(8819639981661/10000000000000 : ℚ),(4409819990831/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-89767061072539/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (165804945671079/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-538641688613883/1910000000000000 : ℚ), (-135653519858179/105000000000000 : ℚ), (-40345386469877337/29270000000000000 : ℚ)]
          pairSlope := ![(27104686683457/29843750000000 : ℚ), (1063915666999/468750000000 : ℚ), (135250271988909/57167968750000 : ℚ)]
          pairLower := ![(3233/8128 : ℚ), (139/161 : ℚ), (3155/3584 : ℚ)]
          pairUpper := ![(21/32 : ℚ), (13/14 : ℚ), (21/22 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6411932933751/10000000000000 : ℚ),(801491616719/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3768294219797/5000000000000 : ℚ),(1507317687919/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(792429302619/10000000000000 : ℚ),(39621465131/500000000000 : ℚ)⟩, ⟨(6676049399889/10000000000000 : ℚ),(667604939989/1000000000000 : ℚ)⟩, ⟨(7042652293223/10000000000000 : ℚ),(880331536653/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(219978733301/250000000000 : ℚ),(8799149332041/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-186701903431131/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (370239005238093/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-495913032065743/2917500000000000 : ℚ), (-70046269348691981/62230000000000000 : ℚ), (-426465700482927/344375000000000 : ℚ)]
          pairSlope := ![(24885062596477/36468750000000 : ℚ), (16215726983168187/7778750000000000 : ℚ), (477518414199/215234375000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (269/324 : ℚ), (1071/1280 : ℚ)]
          pairUpper := ![(2587/4544 : ℚ), (299/337 : ℚ), (967/1024 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1098246490771/2000000000000 : ℚ),(171601014183/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6856277874779/10000000000000 : ℚ),(342813893739/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(6179661024347/10000000000000 : ℚ),(1544915256087/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1092538853559/5000000000000 : ℚ),(2185077707119/10000000000000 : ℚ)⟩, ⟨(1809887100789/2500000000000 : ℚ),(7239548403157/10000000000000 : ℚ)⟩, ⟨(4283626547671/5000000000000 : ℚ),(8567253095343/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-76028589801441/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (149172978857067/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-196071034532341/1167000000000000 : ℚ), (-71559798263450751/62230000000000000 : ℚ), (-240814999645447/190000000000000 : ℚ)]
          pairSlope := ![(30463010907647/45585937500000 : ℚ), (32782214469439251/15557500000000000 : ℚ), (41688452333/18554687500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (269/324 : ℚ), (1071/1280 : ℚ)]
          pairUpper := ![(2587/4544 : ℚ), (299/337 : ℚ), (967/1024 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1357653389311/2500000000000 : ℚ),(1086122711449/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(423786871753/625000000000 : ℚ),(6780589948049/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(3062412103781/5000000000000 : ℚ),(6124824207563/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2124392656677/10000000000000 : ℚ),(1062196328339/5000000000000 : ℚ)⟩, ⟨(3598185464629/5000000000000 : ℚ),(7196370929259/10000000000000 : ℚ)⟩, ⟨(2135688610719/2500000000000 : ℚ),(8542754442877/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-205611972897951/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (393426341589897/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1463038080954077/5250000000000000 : ℚ), (-135330187427651109/112790000000000000 : ℚ), (-782542878115733/602500000000000 : ℚ)]
          pairSlope := ![(148019303554229/164062500000000 : ℚ), (3059034325834419/1409875000000000 : ℚ), (537620436229/235351562500 : ℚ)]
          pairLower := ![(13/32 : ℚ), (553/648 : ℚ), (2199/2560 : ℚ)]
          pairUpper := ![(181/284 : ℚ), (305/337 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1209482193517/2000000000000 : ℚ),(3023705483793/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1457134598481/2000000000000 : ℚ),(3642836496203/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3258932332579/5000000000000 : ℚ),(6517864665159/10000000000000 : ℚ)⟩, ⟨(6633766990071/10000000000000 : ℚ),(829220873759/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1481639809507/5000000000000 : ℚ),(592655923803/2000000000000 : ℚ)⟩, ⟨(1909628301857/2500000000000 : ℚ),(7638513207429/10000000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-83878858069941/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (158798847394473/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1458143588575259/5250000000000000 : ℚ), (-17302151148839933/14098750000000000 : ℚ), (-40080155148481/30125000000000 : ℚ)]
          pairSlope := ![(146080352813243/164062500000000 : ℚ), (30957494241166299/14098750000000000 : ℚ), (1089823906993/470703125000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (553/648 : ℚ), (2199/2560 : ℚ)]
          pairUpper := ![(181/284 : ℚ), (305/337 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2995673502497/5000000000000 : ℚ),(1198269400999/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7218129427021/10000000000000 : ℚ),(3609064713511/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1616601039109/2500000000000 : ℚ),(6466404156437/10000000000000 : ℚ)⟩, ⟨(6583539962973/10000000000000 : ℚ),(3291769981487/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(90540036959/312500000000 : ℚ),(2897281182689/10000000000000 : ℚ)⟩, ⟨(7600502930703/10000000000000 : ℚ),(475031433169/625000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/16 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (1/16 : ℚ)

private def cell010LeftUpper : Fin 4 → ℚ := Function.update cell01LeftUpper 2 (5/16 : ℚ)
private def cell010RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (5/16 : ℚ)

private def cell0100Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-43818115833009/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (409473369600309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-61564195622693/330000000000000 : ℚ), (-9100707193461049/7810000000000000 : ℚ), (-7336054827881/5000000000000 : ℚ)]
          pairSlope := ![(15168055291753/20625000000000 : ℚ), (52027119811417/24406250000000 : ℚ), (481036698037/195312500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (281/337 : ℚ), (235/256 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (29/32 : ℚ), (125/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1610960140919/2500000000000 : ℚ),(6443840563677/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7582840177783/10000000000000 : ℚ),(947855022223/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(992076893997/1250000000000 : ℚ),(7936615151977/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(9379725246087/10000000000000 : ℚ),(1172465655761/1250000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-89482573587411/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (165470366015273/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12196874477291/66000000000000 : ℚ), (-1162931244730811/976250000000000 : ℚ), (-4518851745719/3000000000000 : ℚ)]
          pairSlope := ![(14890774631621/20625000000000 : ℚ), (526248658703019/244062500000000 : ℚ), (1465886895931/585937500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (281/337 : ℚ), (235/256 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (29/32 : ℚ), (125/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6391612399099/10000000000000 : ℚ),(63916123991/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7521380273421/10000000000000 : ℚ),(3760690136711/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(1975680554297/2500000000000 : ℚ),(7902722217189/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(9368609113119/10000000000000 : ℚ),(58553806957/62500000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-238559519766541/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (17280845224821/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-53950681270073/167500000000000 : ℚ), (-9100707193461049/7810000000000000 : ℚ), (-26361116309/16406250000 : ℚ)]
          pairSlope := ![(1320491690833/1308593750000 : ℚ), (52027119811417/24406250000000 : ℚ), (42767366309/16406250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (281/337 : ℚ), (491/512 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (29/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175411411593/250000000000 : ℚ),(7016456463721/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8000391307787/10000000000000 : ℚ),(2000097826947/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(4465407921137/5000000000000 : ℚ),(357232633691/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(3896767417619/10000000000000 : ℚ),(194838370881/500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-3903518051721/3200000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (34971498034121/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-107890272825707/335000000000000 : ℚ), (-1162931244730811/976250000000000 : ℚ), (-96815670179/58593750000 : ℚ)]
          pairSlope := ![(10463381196541/10468750000000 : ℚ), (526248658703019/244062500000000 : ℚ), (155409420179/58593750000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (281/337 : ℚ), (491/512 : ℚ)]
          pairUpper := ![(79/112 : ℚ), (29/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13941135899/20000000000 : ℚ),(6970567949501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7948067735027/10000000000000 : ℚ),(1987016933757/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(4456067029373/5000000000000 : ℚ),(8912134058747/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-198250693107769/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (384497992488339/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3489644399879239/22695000000000000 : ℚ), (-384271210336263/370000000000000 : ℚ), (-15743541985187447/10790000000000000 : ℚ)]
          pairSlope := ![(23162623304201/35460937500000 : ℚ), (22938337313879/11562500000000 : ℚ), (1034504939111/421484375000 : ℚ)]
          pairLower := ![(37/128 : ℚ), (134/169 : ℚ), (2343/2560 : ℚ)]
          pairUpper := ![(4619/8128 : ℚ), (7/8 : ℚ), (437/448 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2915451369231/5000000000000 : ℚ),(5830902738463/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1780083298557/2500000000000 : ℚ),(7120333194229/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1336068921121/2500000000000 : ℚ),(1068855136897/2000000000000 : ℚ)⟩, ⟨(1968236500969/2500000000000 : ℚ),(7872946003877/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2174320305857/10000000000000 : ℚ),(1087160152929/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(4675405101303/5000000000000 : ℚ),(9350810202607/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-80821258177167/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (155090348424913/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-91859263913483/605200000000000 : ℚ), (-588002504840717/555000000000000 : ℚ), (-1243166460705889/830000000000000 : ℚ)]
          pairSlope := ![(75536975083101/118203125000000 : ℚ), (4341208072201/2167968750000 : ℚ), (202062888181/81054687500 : ℚ)]
          pairLower := ![(37/128 : ℚ), (134/169 : ℚ), (2343/2560 : ℚ)]
          pairUpper := ![(4619/8128 : ℚ), (7/8 : ℚ), (437/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5772947012653/10000000000000 : ℚ),(2886473506327/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7049561292041/10000000000000 : ℚ),(3524780646021/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(5282624701817/10000000000000 : ℚ),(2641312350909/5000000000000 : ℚ)⟩, ⟨(195953893773/250000000000 : ℚ),(7838155750921/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1056870411531/5000000000000 : ℚ),(2113740823063/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(2334798587209/2500000000000 : ℚ),(9339194348837/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-216382032979883/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (406278728051967/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1182141565861883/4591500000000000 : ℚ), (-384271210336263/370000000000000 : ℚ), (-679691662599/423828125000 : ℚ)]
          pairSlope := ![(315378824202101/358710937500000 : ℚ), (22938337313879/11562500000000 : ℚ), (1103519787599/423828125000 : ℚ)]
          pairLower := ![(95/256 : ℚ), (134/169 : ℚ), (4903/5120 : ℚ)]
          pairUpper := ![(83/127 : ℚ), (7/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6364177440583/10000000000000 : ℚ),(795522180073/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752368014911/1000000000000 : ℚ),(7523680149111/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1336068921121/2500000000000 : ℚ),(1068855136897/2000000000000 : ℚ)⟩, ⟨(22241200531/25000000000 : ℚ),(8896480212401/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3171325377307/10000000000000 : ℚ),(792831344327/2500000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-88355972880571/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (6565663099347/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1962052428789791/7652500000000000 : ℚ), (-588002504840717/555000000000000 : ℚ), (-349467446359/211914062500 : ℚ)]
          pairSlope := ![(3240927712188/3736572265625 : ℚ), (4341208072201/2167968750000 : ℚ), (561381508859/211914062500 : ℚ)]
          pairLower := ![(95/256 : ℚ), (134/169 : ℚ), (4903/5120 : ℚ)]
          pairUpper := ![(83/127 : ℚ), (7/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6311140920039/10000000000000 : ℚ),(157778523001/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(932622599339/1250000000000 : ℚ),(7460980794713/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(5282624701817/10000000000000 : ℚ),(2641312350909/5000000000000 : ℚ)⟩, ⟨(8877236982281/10000000000000 : ℚ),(4438618491141/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3104591909619/10000000000000 : ℚ),(155229595481/500000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell010LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0100Data) reserveBounds (by decide +kernel)

private def cell0101Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 1 (1/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-246713524450593/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (17650425687273/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1320317037137777/3525000000000000 : ℚ), (-1450230093804433/1128125000000000 : ℚ), (-48096685789795647/31330000000000000 : ℚ)]
            pairSlope := ![(238269161222911/220312500000000 : ℚ), (10227406871134453/4512500000000000 : ℚ), (15499667947533/6119140625000 : ℚ)]
            pairLower := ![(103/224 : ℚ), (601/689 : ℚ), (6761/7168 : ℚ)]
            pairUpper := ![(73/104 : ℚ), (41/44 : ℚ), (173/176 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3628140065449/5000000000000 : ℚ),(7256280130899/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8171493373737/10000000000000 : ℚ),(4085746686869/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(1382926729751/2000000000000 : ℚ),(1728658412189/2500000000000 : ℚ)⟩, ⟨(1707988458691/2000000000000 : ℚ),(533746393341/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(3845755822313/10000000000000 : ℚ),(1922877911157/5000000000000 : ℚ)⟩, ⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩, ⟨(95464142381/100000000000 : ℚ),(9546414238101/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-100986357194741/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (178708308457393/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1322948431322809/3525000000000000 : ℚ), (-950537557094823/722000000000000 : ℚ), (-49418351316170817/31330000000000000 : ℚ)]
            pairSlope := ![(236386158564647/220312500000000 : ℚ), (2072695986625121/902500000000000 : ℚ), (1969646962052/764892578125 : ℚ)]
            pairLower := ![(103/224 : ℚ), (601/689 : ℚ), (6761/7168 : ℚ)]
            pairUpper := ![(73/104 : ℚ), (41/44 : ℚ), (173/176 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3606655614097/5000000000000 : ℚ),(1442662245639/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8123104929881/10000000000000 : ℚ),(4061552464941/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(171688792587/250000000000 : ℚ),(6867551703481/10000000000000 : ℚ)⟩, ⟨(851501824833/1000000000000 : ℚ),(8515018248331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(755659554533/2000000000000 : ℚ),(1889148886333/5000000000000 : ℚ)⟩, ⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩, ⟨(953821147537/1000000000000 : ℚ),(9538211475371/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-52284316469933/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (91529147525301/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3543549892921851/6865000000000000 : ℚ), (-1450230093804433/1128125000000000 : ℚ), (-324979430921/198730468750 : ℚ)]
            pairSlope := ![(140646747773623/107265625000000 : ℚ), (10227406871134453/4512500000000000 : ℚ), (523709899671/198730468750 : ℚ)]
            pairLower := ![(239/448 : ℚ), (601/689 : ℚ), (13929/14336 : ℚ)]
            pairUpper := ![(10/13 : ℚ), (41/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3844435034553/5000000000000 : ℚ),(7688870069107/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8474921067157/10000000000000 : ℚ),(4237460533579/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(1382926729751/2000000000000 : ℚ),(1728658412189/2500000000000 : ℚ)⟩, ⟨(9251843000469/10000000000000 : ℚ),(925184300047/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-107121562973387/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (185543047639609/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3570856558012879/6865000000000000 : ℚ), (-950537557094823/722000000000000 : ℚ), (-3342988548733/1987304687500 : ℚ)]
            pairSlope := ![(280612981107459/214531250000000 : ℚ), (2072695986625121/902500000000000 : ℚ), (5330293236233/1987304687500 : ℚ)]
            pairLower := ![(239/448 : ℚ), (601/689 : ℚ), (13929/14336 : ℚ)]
            pairUpper := ![(10/13 : ℚ), (41/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7651540212383/10000000000000 : ℚ),(239110631637/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8433774892709/10000000000000 : ℚ),(843377489271/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(171688792587/250000000000 : ℚ),(6867551703481/10000000000000 : ℚ)⟩, ⟨(115481619221/125000000000 : ℚ),(9238529537681/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-243490781361803/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (437622592063473/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25744726420621291/64815000000000000 : ℚ), (-2249989741542627/1762000000000000 : ℚ), (-1898140647710819/1255000000000000 : ℚ)]
            pairSlope := ![(70921689439223/63295898437500 : ℚ), (198844852382961/88100000000000 : ℚ), (12302820258069/4902343750000 : ℚ)]
            pairLower := ![(3611/7648 : ℚ), (293/337 : ℚ), (479/512 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (40/43 : ℚ), (345/352 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7161493569463/10000000000000 : ℚ),(895186696183/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8104122075249/10000000000000 : ℚ),(32416488301/40000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1318302102541/10000000000000 : ℚ),(659151051271/5000000000000 : ℚ)⟩, ⟨(1713491093141/2500000000000 : ℚ),(1370792874513/2000000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(32133437069/39062500000 : ℚ),(1645231977933/2000000000000 : ℚ)⟩, ⟨(9472101982941/10000000000000 : ℚ),(4736050991471/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-99642937821291/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (177191766060749/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-51645998462252323/129630000000000000 : ℚ), (-2879981291644399/2202500000000000 : ℚ), (-389953499024461/251000000000000 : ℚ)]
            pairSlope := ![(901538900985653/810187500000000 : ℚ), (5036647262380051/2202500000000000 : ℚ), (1250382350217/490234375000 : ℚ)]
            pairLower := ![(3611/7648 : ℚ), (293/337 : ℚ), (479/512 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (40/43 : ℚ), (345/352 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7117352701519/10000000000000 : ℚ),(88966908769/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8054171184579/10000000000000 : ℚ),(402708559229/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1269752057373/10000000000000 : ℚ),(634876028687/5000000000000 : ℚ)⟩, ⟨(6806184671359/10000000000000 : ℚ),(10634663549/15625000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(8196467540003/10000000000000 : ℚ),(2049116885001/2500000000000 : ℚ)⟩, ⟨(9462593567289/10000000000000 : ℚ),(946259356729/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-260304337374581/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (456413297583357/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5563682230858907/10010800000000000 : ℚ), (-2249989741542627/1762000000000000 : ℚ), (-174732157499/107421875000 : ℚ)]
            pairSlope := ![(83770036808101/61101074218750 : ℚ), (198844852382961/88100000000000 : ℚ), (282154032499/107421875000 : ℚ)]
            pairLower := ![(8443/15296 : ℚ), (293/337 : ℚ), (991/1024 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (40/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382800496139/500000000000 : ℚ),(7656009922781/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1690419620679/2000000000000 : ℚ),(2113024525849/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1004965315279/5000000000000 : ℚ),(2009930630559/10000000000000 : ℚ)⟩, ⟨(1713491093141/2500000000000 : ℚ),(1370792874513/2000000000000 : ℚ)⟩, ⟨(4576768951251/5000000000000 : ℚ),(9153537902503/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(32133437069/39062500000 : ℚ),(1645231977933/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-106655294994427/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (185028704469653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-140348515899578959/250270000000000000 : ℚ), (-2879981291644399/2202500000000000 : ℚ), (-49016040707/29296875000 : ℚ)]
            pairSlope := ![(5355162937229763/3910468750000000 : ℚ), (5036647262380051/2202500000000000 : ℚ), (78312915707/29296875000 : ℚ)]
            pairLower := ![(8443/15296 : ℚ), (293/337 : ℚ), (991/1024 : ℚ)]
            pairUpper := ![(11/14 : ℚ), (40/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7618235356743/10000000000000 : ℚ),(952279419593/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8410395657711/10000000000000 : ℚ),(525649728607/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(390217740707/2000000000000 : ℚ),(121943043971/625000000000 : ℚ)⟩, ⟨(6806184671359/10000000000000 : ℚ),(10634663549/15625000000 : ℚ)⟩, ⟨(4569278963611/5000000000000 : ℚ),(9138557927223/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(8196467540003/10000000000000 : ℚ),(2049116885001/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-227956808561401/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (419829997214241/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27363891011751901/79530000000000000 : ℚ), (-3141852104709073/2670000000000000 : ℚ), (-13207687508686387/8735000000000000 : ℚ)]
          pairSlope := ![(319518322008179/310664062500000 : ℚ), (1431663332442629/667500000000000 : ℚ), (8562233564759/3412109375000 : ℚ)]
          pairLower := ![(113/256 : ℚ), (283/338 : ℚ), (4779/5120 : ℚ)]
          pairUpper := ![(697/1016 : ℚ), (10/11 : ℚ), (55/56 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(670461201651/1000000000000 : ℚ),(6704612016511/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7774629578041/10000000000000 : ℚ),(3887314789021/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(3095410771299/5000000000000 : ℚ),(6190821542599/10000000000000 : ℚ)⟩, ⟨(415098431271/500000000000 : ℚ),(8301968625421/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1807529915209/5000000000000 : ℚ),(3615059830419/10000000000000 : ℚ)⟩, ⟨(386553628633/500000000000 : ℚ),(7731072572661/10000000000000 : ℚ)⟩, ⟨(9525144848957/10000000000000 : ℚ),(4762572424479/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-93172207243287/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (169780216993321/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-27377738260975183/79530000000000000 : ℚ), (-1070808146515301/890000000000000 : ℚ), (-13566881862731761/8735000000000000 : ℚ)]
          pairSlope := ![(79135363120499/77666015625000 : ℚ), (965581333180607/445000000000000 : ℚ), (1740422995563/682421875000 : ℚ)]
          pairLower := ![(113/256 : ℚ), (283/338 : ℚ), (4779/5120 : ℚ)]
          pairUpper := ![(697/1016 : ℚ), (10/11 : ℚ), (55/56 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6655157660233/10000000000000 : ℚ),(3327578830117/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1543456518121/2000000000000 : ℚ),(3858641295303/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(6136090720631/10000000000000 : ℚ),(767011340079/1250000000000 : ℚ)⟩, ⟨(1034175998391/1250000000000 : ℚ),(8273407987129/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(110861937561/312500000000 : ℚ),(3547582001953/10000000000000 : ℚ)⟩, ⟨(153886354483/200000000000 : ℚ),(7694317724151/10000000000000 : ℚ)⟩, ⟨(9516567269673/10000000000000 : ℚ),(4758283634837/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-242887331502929/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (436939399614717/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-36480156046666937/78735000000000000 : ℚ), (-3141852104709073/2670000000000000 : ℚ), (-9833842049/6054687500 : ℚ)]
          pairSlope := ![(23640992715253/19222412109375 : ℚ), (1431663332442629/667500000000000 : ℚ), (15888529549/6054687500 : ℚ)]
          pairLower := ![(259/512 : ℚ), (283/338 : ℚ), (9899/10240 : ℚ)]
          pairUpper := ![(95/127 : ℚ), (10/11 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3571872522101/5000000000000 : ℚ),(7143745044203/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1618294072647/2000000000000 : ℚ),(2022867590809/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1588109590313/10000000000000 : ℚ),(794054795157/5000000000000 : ℚ)⟩, ⟨(3095410771299/5000000000000 : ℚ),(6190821542599/10000000000000 : ℚ)⟩, ⟨(2281532718701/2500000000000 : ℚ),(1825226174961/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(386553628633/500000000000 : ℚ),(7731072572661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-99391422673659/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (35381402913307/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12230589413335507/26245000000000000 : ℚ), (-1070808146515301/890000000000000 : ℚ), (-10114588533/6054687500 : ℚ)]
          pairSlope := ![(125551751594369/102519531250000 : ℚ), (965581333180607/445000000000000 : ℚ), (16169276033/6054687500 : ℚ)]
          pairLower := ![(259/512 : ℚ), (283/338 : ℚ), (9899/10240 : ℚ)]
          pairUpper := ![(95/127 : ℚ), (10/11 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7099387333831/10000000000000 : ℚ),(887423416729/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4020613967421/5000000000000 : ℚ),(8041227934843/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(383726654423/2500000000000 : ℚ),(1534906617693/10000000000000 : ℚ)⟩, ⟨(6136090720631/10000000000000 : ℚ),(767011340079/1250000000000 : ℚ)⟩, ⟨(1138836227273/1250000000000 : ℚ),(1822137963637/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(153886354483/200000000000 : ℚ),(7694317724151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell010RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0101Data) reserveBounds (by decide +kernel)

private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  covered_rational_split 2 cell0100Proof cell0101Proof

private def cell011Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-211277479029199/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (400217514069609/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1696253592889517/7614000000000000 : ℚ), (-2229054477660947/1950000000000000 : ℚ), (-126905373665573/90000000000000 : ℚ)]
            pairSlope := ![(75540853928531/92944335937500 : ℚ), (256721740667329/121875000000000 : ℚ), (1689611761127/703125000000 : ℚ)]
            pairLower := ![(695/2032 : ℚ), (19/23 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(325/512 : ℚ), (101/112 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6214043500857/10000000000000 : ℚ),(3107021750429/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7411435445733/10000000000000 : ℚ),(3705717722867/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8625514283/156250000000 : ℚ),(552032914113/10000000000000 : ℚ)⟩, ⟨(119398689751/200000000000 : ℚ),(5969934487551/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(732818101981/2500000000000 : ℚ),(117250896317/400000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩, ⟨(4589249150787/5000000000000 : ℚ),(367139932063/400000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-17246696402913/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (161621304948983/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8426327055786947/38070000000000000 : ℚ), (-2277912429728093/1950000000000000 : ℚ), (-26038103095739/18000000000000 : ℚ)]
            pairSlope := ![(74365172615941/92944335937500 : ℚ), (32447608213937/15234375000000 : ℚ), (428762039923/175781250000 : ℚ)]
            pairLower := ![(695/2032 : ℚ), (19/23 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(325/512 : ℚ), (101/112 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(615953442961/1000000000000 : ℚ),(6159534429611/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3673211476113/5000000000000 : ℚ),(7346422952227/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(261600176113/5000000000000 : ℚ),(523200352227/10000000000000 : ℚ)⟩, ⟨(184786770433/312500000000 : ℚ),(5913176653857/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1432705256679/5000000000000 : ℚ),(2865410513359/10000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩, ⟨(286373112233/312500000000 : ℚ),(9163939591457/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-235790465183607/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (428856941695887/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18728684547208387/47410000000000000 : ℚ), (-2229054477660947/1950000000000000 : ℚ), (-32192129007/20312500000 : ℚ)]
            pairSlope := ![(84052261402507/74078125000000 : ℚ), (256721740667329/121875000000000 : ℚ), (52504629007/20312500000 : ℚ)]
            pairLower := ![(1831/4064 : ℚ), (19/23 : ℚ), (243/256 : ℚ)]
            pairUpper := ![(95/128 : ℚ), (101/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6935013681869/10000000000000 : ℚ),(693501368187/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(794179521659/1000000000000 : ℚ),(7941795216591/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(290418013353/2500000000000 : ℚ),(1161672053413/10000000000000 : ℚ)⟩, ⟨(119398689751/200000000000 : ℚ),(5969934487551/10000000000000 : ℚ)⟩, ⟨(1085923034353/1250000000000 : ℚ),(347495370993/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-96434357161349/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (173539282319777/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18791908629370523/47410000000000000 : ℚ), (-2277912429728093/1950000000000000 : ℚ), (-827411342703/507812500000 : ℚ)]
            pairSlope := ![(417625335394471/370390625000000 : ℚ), (32447608213937/15234375000000 : ℚ), (1335223842703/507812500000 : ℚ)]
            pairLower := ![(1831/4064 : ℚ), (19/23 : ℚ), (243/256 : ℚ)]
            pairUpper := ![(95/128 : ℚ), (101/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3444084184333/5000000000000 : ℚ),(6888168368667/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7888149196353/10000000000000 : ℚ),(3944074598177/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(279068155867/2500000000000 : ℚ),(1116272623469/10000000000000 : ℚ)⟩, ⟨(184786770433/312500000000 : ℚ),(5913176653857/10000000000000 : ℚ)⟩, ⟨(541548509831/625000000000 : ℚ),(8664776157297/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-202467628620013/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (389627360803521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-969361482678353/4250000000000000 : ℚ), (-9465501409473027/9334000000000000 : ℚ), (-381170469443/259765625000 : ℚ)]
          pairSlope := ![(229191017302407/265625000000000 : ℚ), (9122573756614491/4667000000000000 : ℚ), (640936094443/259765625000 : ℚ)]
          pairLower := ![(359/1136 : ℚ), (127/162 : ℚ), (1147/1280 : ℚ)]
          pairUpper := ![(49/71 : ℚ), (293/337 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(744366281691/1250000000000 : ℚ),(5954930253529/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7215321496361/10000000000000 : ℚ),(3607660748181/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(89179187681/2000000000000 : ℚ),(222947969203/5000000000000 : ℚ)⟩, ⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(7436255622227/10000000000000 : ℚ),(1859063905557/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1836969217811/5000000000000 : ℚ),(3673938435623/10000000000000 : ℚ)⟩, ⟨(1713491093141/2500000000000 : ℚ),(1370792874513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-82572562902057/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (157220588421589/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-56746812530333/250000000000000 : ℚ), (-12064639383178103/11667500000000000 : ℚ), (-1565361869843/1039062500000 : ℚ)]
          pairSlope := ![(13304152326727/15625000000000 : ℚ), (23010032602185147/11667500000000000 : ℚ), (2604424369843/1039062500000 : ℚ)]
          pairLower := ![(359/1136 : ℚ), (127/162 : ℚ), (1147/1280 : ℚ)]
          pairUpper := ![(49/71 : ℚ), (293/337 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(737255025911/1250000000000 : ℚ),(5898040207289/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7146390382799/10000000000000 : ℚ),(17865975957/25000000000 : ℚ)⟩]
          lowerPowers := ![⟨(420939152473/10000000000000 : ℚ),(210469576237/5000000000000 : ℚ)⟩, ⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(1848893907539/2500000000000 : ℚ),(7395575630157/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1803220206901/5000000000000 : ℚ),(3606440413803/10000000000000 : ℚ)⟩, ⟨(6806184671359/10000000000000 : ℚ),(10634663549/15625000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-47741315785031/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (432188793107883/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-724184703972931/1702500000000000 : ℚ), (-265005739583761/210000000000000 : ℚ), (-138136007495353/93750000000000 : ℚ)]
            pairSlope := ![(62293675584739/53203125000000 : ℚ), (8402374274467/3750000000000 : ℚ), (7234537259257/2929687500000 : ℚ)]
            pairLower := ![(1963/4064 : ℚ), (139/161 : ℚ), (1649/1792 : ℚ)]
            pairUpper := ![(47/64 : ℚ), (13/14 : ℚ), (43/44 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7020781733091/10000000000000 : ℚ),(1755195433273/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000437021083/1250000000000 : ℚ),(1600699233733/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1401876710639/10000000000000 : ℚ),(17523458883/125000000000 : ℚ)⟩, ⟨(3362637870373/5000000000000 : ℚ),(6725275740747/10000000000000 : ℚ)⟩, ⟨(399441478169/500000000000 : ℚ),(7988829563381/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩, ⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(1879631000699/2000000000000 : ℚ),(1174769375437/1250000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-19529844683361/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (174927346660847/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8727905276509909/20430000000000000 : ℚ), (-135653519858179/105000000000000 : ℚ), (-8509539107251117/5625000000000000 : ℚ)]
            pairSlope := ![(371670882403637/319218750000000 : ℚ), (1063915666999/468750000000 : ℚ), (55119625507331/21972656250000 : ℚ)]
            pairLower := ![(1963/4064 : ℚ), (139/161 : ℚ), (1649/1792 : ℚ)]
            pairUpper := ![(47/64 : ℚ), (13/14 : ℚ), (43/44 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697494452977/1000000000000 : ℚ),(6974944529771/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3975621515019/5000000000000 : ℚ),(7951243030039/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(675893321539/5000000000000 : ℚ),(1351786643079/10000000000000 : ℚ)⟩, ⟨(6676049399889/10000000000000 : ℚ),(667604939989/1000000000000 : ℚ)⟩, ⟨(7955679672591/10000000000000 : ℚ),(497229979537/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩, ⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(9387358257197/10000000000000 : ℚ),(4693679128599/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-258634114726323/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (454567204222929/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-300210413497289/496250000000000 : ℚ), (-265005739583761/210000000000000 : ℚ), (-102151918273/63476562500 : ℚ)]
            pairSlope := ![(44884264517677/31015625000000 : ℚ), (8402374274467/3750000000000 : ℚ), (165628480773/63476562500 : ℚ)]
            pairLower := ![(4619/8128 : ℚ), (139/161 : ℚ), (3441/3584 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (13/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7606885727243/10000000000000 : ℚ),(1901721431811/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8417911189313/10000000000000 : ℚ),(4208955594657/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2174320305857/10000000000000 : ℚ),(1087160152929/5000000000000 : ℚ)⟩, ⟨(3362637870373/5000000000000 : ℚ),(6725275740747/10000000000000 : ℚ)⟩, ⟨(8958906692283/10000000000000 : ℚ),(2239726673071/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-105958317977131/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (184258337348327/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12136151685443399/19850000000000000 : ℚ), (-135653519858179/105000000000000 : ℚ), (-924445722901/558593750000 : ℚ)]
            pairSlope := ![(224524221351091/155078125000000 : ℚ), (1063915666999/468750000000 : ℚ), (1483039472901/558593750000 : ℚ)]
            pairLower := ![(4619/8128 : ℚ), (139/161 : ℚ), (3441/3584 : ℚ)]
            pairUpper := ![(13/16 : ℚ), (13/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7568451284079/10000000000000 : ℚ),(94605641051/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4187689485189/5000000000000 : ℚ),(8375378970379/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1056870411531/5000000000000 : ℚ),(2113740823063/10000000000000 : ℚ)⟩, ⟨(6676049399889/10000000000000 : ℚ),(667604939989/1000000000000 : ℚ)⟩, ⟨(279396440337/312500000000 : ℚ),(1788137218157/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-222241968897619/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (413171978554503/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-16835597001007/44240000000000 : ℚ), (-94449602097330837/81670000000000000 : ℚ), (-136711954165493/93125000000000 : ℚ)]
            pairSlope := ![(7550703892863/6912500000000 : ℚ), (21660998114274579/10208750000000000 : ℚ), (716994065663/291015625000 : ℚ)]
            pairLower := ![(1051/2272 : ℚ), (269/324 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(401/568 : ℚ), (305/337 : ℚ), (125/128 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6536528496987/10000000000000 : ℚ),(1634132124247/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3825666468097/5000000000000 : ℚ),(1530266587239/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1247454891399/10000000000000 : ℚ),(6237274457/50000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(7945737114761/10000000000000 : ℚ),(3972868557381/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(488269180653/1250000000000 : ℚ),(156246137809/400000000000 : ℚ)⟩, ⟨(1909628301857/2500000000000 : ℚ),(7638513207429/10000000000000 : ℚ)⟩, ⟨(9379725246087/10000000000000 : ℚ),(1172465655761/1250000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-18158739281023/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (167009156974121/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7533076788679/19750000000000 : ℚ), (-6033779370197087/5104375000000000 : ℚ), (-112283310330381/74500000000000 : ℚ)]
            pairSlope := ![(26761502954717/24687500000000 : ℚ), (5476725714110427/2552187500000000 : ℚ), (291327117157/116406250000 : ℚ)]
            pairLower := ![(1051/2272 : ℚ), (269/324 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(401/568 : ℚ), (305/337 : ℚ), (125/128 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1297052805787/2000000000000 : ℚ),(810658003617/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1518265063401/2000000000000 : ℚ),(3795662658503/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(600142763911/5000000000000 : ℚ),(1200285527823/10000000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(3955986763667/5000000000000 : ℚ),(1582394705467/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3838743565611/10000000000000 : ℚ),(959685891403/2500000000000 : ℚ)⟩, ⟨(7600502930703/10000000000000 : ℚ),(475031433169/625000000000 : ℚ)⟩, ⟨(9368609113119/10000000000000 : ℚ),(58553806957/62500000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-9635762449923/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (434678248014921/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-945152347361773/1795000000000000 : ℚ), (-94449602097330837/81670000000000000 : ℚ), (-656069143243/408203125000 : ℚ)]
            pairSlope := ![(14893776975913/11218750000000 : ℚ), (21660998114274579/10208750000000000 : ℚ), (1064272268243/408203125000 : ℚ)]
            pairLower := ![(2443/4544 : ℚ), (269/324 : ℚ), (4911/5120 : ℚ)]
            pairUpper := ![(55/71 : ℚ), (305/337 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7085119448471/10000000000000 : ℚ),(885639931059/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8049597185461/10000000000000 : ℚ),(4024798592731/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(46800435909/250000000000 : ℚ),(1872017436361/10000000000000 : ℚ)⟩, ⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(2233931932939/2500000000000 : ℚ),(8935727731757/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(1909628301857/2500000000000 : ℚ),(7638513207429/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-98560719120007/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (35192934080051/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-142917564229579/269250000000000 : ℚ), (-6033779370197087/5104375000000000 : ℚ), (-674670405567/408203125000 : ℚ)]
            pairSlope := ![(111473580002257/84140625000000 : ℚ), (5476725714110427/2552187500000000 : ℚ), (1082873530567/408203125000 : ℚ)]
            pairLower := ![(2443/4544 : ℚ), (269/324 : ℚ), (4911/5120 : ℚ)]
            pairUpper := ![(55/71 : ℚ), (305/337 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7040051365713/10000000000000 : ℚ),(3520025682857/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3999197054551/5000000000000 : ℚ),(7998394109103/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(580743189/3200000000 : ℚ),(907411232813/5000000000000 : ℚ)⟩, ⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(1114640808679/1250000000000 : ℚ),(8917126469433/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(7600502930703/10000000000000 : ℚ),(475031433169/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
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

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 1 (1/16 : ℚ)
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-155201296944547/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (329573475776223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19748238203923/479375000000000 : ℚ), (-609826098840443/662000000000000 : ℚ), (-18419879147324397/15080000000000000 : ℚ)]
            pairSlope := ![(10747698575241/29960937500000 : ℚ), (95210003978231/51718750000000 : ℚ), (51880333783479/23562500000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (85/113 : ℚ), (2005/2432 : ℚ)]
            pairUpper := ![(1051/2272 : ℚ), (27/32 : ℚ), (607/640 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4564744027779/10000000000000 : ℚ),(228237201389/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3051606257187/5000000000000 : ℚ),(9765140023/16000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2317871237557/5000000000000 : ℚ),(927148495023/2000000000000 : ℚ)⟩, ⟨(1187509719253/2000000000000 : ℚ),(2968774298133/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1247454891399/10000000000000 : ℚ),(6237274457/50000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩, ⟨(4334046239803/5000000000000 : ℚ),(8668092479607/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-62985033053457/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (26466960285909/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-306358350353461/7670000000000000 : ℚ), (-12123560060161/12929687500000 : ℚ), (-3769607416884883/3016000000000000 : ℚ)]
            pairSlope := ![(41444049411871/119843750000000 : ℚ), (191783079749017/103437500000000 : ℚ), (52528775091693/23562500000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (85/113 : ℚ), (2005/2432 : ℚ)]
            pairUpper := ![(1051/2272 : ℚ), (27/32 : ℚ), (607/640 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1124732733097/2500000000000 : ℚ),(4498930932389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6015218246797/10000000000000 : ℚ),(3007609123399/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4570211787743/10000000000000 : ℚ),(142819118367/312500000000 : ℚ)⟩, ⟨(5880506271469/10000000000000 : ℚ),(588050627147/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(600142763911/5000000000000 : ℚ),(1200285527823/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩, ⟨(2161294661179/2500000000000 : ℚ),(8645178644717/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-138690410681443/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (307040404729869/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-157105440433591/4032500000000000 : ℚ), (-1113484429604099/1370000000000000 : ℚ), (-5620544929315717/4670000000000000 : ℚ)]
            pairSlope := ![(34360506476079/100812500000000 : ℚ), (29162321496131/17125000000000 : ℚ), (159225727686591/72968750000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (121/170 : ℚ), (157/192 : ℚ)]
            pairUpper := ![(2241/5024 : ℚ), (13/16 : ℚ), (575/608 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4079129725923/10000000000000 : ℚ),(1019782431481/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5685933420923/10000000000000 : ℚ),(1421483355231/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(998270921531/2500000000000 : ℚ),(31944669489/80000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(565365123483/5000000000000 : ℚ),(1130730246967/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4300644268149/5000000000000 : ℚ),(8601288536299/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-11233467568559/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (24606097122871/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-121678964992507/3226000000000000 : ℚ), (-565394944719461/685000000000000 : ℚ), (-5749665531428849/4670000000000000 : ℚ)]
            pairSlope := ![(10334029197297/31503906250000 : ℚ), (29304291846083/17125000000000 : ℚ), (161174109529677/72968750000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (121/170 : ℚ), (157/192 : ℚ)]
            pairUpper := ![(2241/5024 : ℚ), (13/16 : ℚ), (575/608 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(802390540611/2000000000000 : ℚ),(250747043941/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1398073700163/2500000000000 : ℚ),(5592294800653/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(3925773459229/10000000000000 : ℚ),(392577345923/1000000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(271499247139/2500000000000 : ℚ),(1085996988557/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(4288661155301/5000000000000 : ℚ),(8577322310603/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-144369109896883/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (314897068225683/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-24143534733659/553750000000000 : ℚ), (-46850042607932723/52310000000000000 : ℚ), (-528083396075977/470000000000000 : ℚ)]
            pairSlope := ![(26161765276881/69218750000000 : ℚ), (11829138592259989/6538750000000000 : ℚ), (48037032929/22949218750 : ℚ)]
            pairLower := ![(1/8 : ℚ), (121/163 : ℚ), (957/1216 : ℚ)]
            pairUpper := ![(599/1248 : ℚ), (283/338 : ℚ), (4779/5120 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4246150291083/10000000000000 : ℚ),(1061537572771/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1457856797341/2500000000000 : ℚ),(1166285437873/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(89463104269/200000000000 : ℚ),(4473155213451/10000000000000 : ℚ)⟩, ⟨(654713947191/1250000000000 : ℚ),(5237711577529/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1378075589789/10000000000000 : ℚ),(137807558979/1000000000000 : ℚ)⟩, ⟨(3095410771299/5000000000000 : ℚ),(6190821542599/10000000000000 : ℚ)⟩, ⟨(415098431271/500000000000 : ℚ),(8301968625421/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-58510582631113/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (126272437362071/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-187557021006017/4430000000000000 : ℚ), (-1191573953145879/1307750000000000 : ℚ), (-13623693724533479/11867500000000000 : ℚ)]
            pairSlope := ![(2526355883649/6921875000000 : ℚ), (1488469901484423/817343750000000 : ℚ), (58862926938503/27814453125000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (121/163 : ℚ), (957/1216 : ℚ)]
            pairUpper := ![(599/1248 : ℚ), (283/338 : ℚ), (4779/5120 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522415916349/1250000000000 : ℚ),(4179327330793/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(573965624373/1000000000000 : ℚ),(5739656243731/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4407008176343/10000000000000 : ℚ),(550876022043/1250000000000 : ℚ)⟩, ⟨(5175359200891/10000000000000 : ℚ),(1293839800223/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(33210365901/250000000000 : ℚ),(1328414636041/10000000000000 : ℚ)⟩, ⟨(6136090720631/10000000000000 : ℚ),(767011340079/1250000000000 : ℚ)⟩, ⟨(1034175998391/1250000000000 : ℚ),(8273407987129/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-129338989522447/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (58767479243883/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-94298544768439/2292500000000000 : ℚ), (-3036817997960989/3858000000000000 : ℚ), (-16155601066999089/14570000000000000 : ℚ)]
            pairSlope := ![(821231424807/2292500000000 : ℚ), (1006393726560413/602812500000000 : ℚ), (59092922931329/28457031250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (115/164 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(1257/2720 : ℚ), (91/113 : ℚ), (9057/9728 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3804087927129/10000000000000 : ℚ),(380408792713/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2720716631661/5000000000000 : ℚ),(5441433263323/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1917678430967/5000000000000 : ℚ),(767071372387/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(622069936503/5000000000000 : ℚ),(1244139873007/10000000000000 : ℚ)⟩, ⟨(2786570057611/5000000000000 : ℚ),(5573140115223/10000000000000 : ℚ)⟩, ⟨(8245066745513/10000000000000 : ℚ),(4122533372757/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-52312496255737/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (117587958357529/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-365703208098903/9170000000000000 : ℚ), (-7705539718528007/9645000000000000 : ℚ), (-8251290905611369/7285000000000000 : ℚ)]
            pairSlope := ![(9895609511839/28656250000000 : ℚ), (8085679042035977/4822500000000000 : ℚ), (59730931156003/28457031250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (115/164 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(1257/2720 : ℚ), (91/113 : ℚ), (9057/9728 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(233537929713/625000000000 : ℚ),(3736606875409/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5344907198069/10000000000000 : ℚ),(534490719807/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(941973071207/2500000000000 : ℚ),(3767892284829/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(598518435277/5000000000000 : ℚ),(239407374111/2000000000000 : ℚ)⟩, ⟨(5513128425997/10000000000000 : ℚ),(2756564212999/5000000000000 : ℚ)⟩, ⟨(4107827711351/5000000000000 : ℚ),(8215655422703/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/16 : ℚ)
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-187007851788327/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (370620892342989/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-369002398740483/2330000000000000 : ℚ), (-609826098840443/662000000000000 : ℚ), (-25064260935787/16679687500000 : ℚ)]
            pairSlope := ![(50480337357639/72812500000000 : ℚ), (95210003978231/51718750000000 : ℚ), (41743948435787/16679687500000 : ℚ)]
            pairLower := ![(13/48 : ℚ), (85/113 : ℚ), (4437/4864 : ℚ)]
            pairUpper := ![(87/142 : ℚ), (27/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5500230934949/10000000000000 : ℚ),(110004618699/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6863349858203/10000000000000 : ℚ),(1715837464551/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146982528667/5000000000000 : ℚ),(58793011467/2000000000000 : ℚ)⟩, ⟨(2317871237557/5000000000000 : ℚ),(927148495023/2000000000000 : ℚ)⟩, ⟨(3901475041163/5000000000000 : ℚ),(7802950082327/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-76155486940467/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (149331372846887/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-912160249835523/5825000000000000 : ℚ), (-12123560060161/12929687500000 : ℚ), (-735537339657/476562500000 : ℚ)]
            pairSlope := ![(247515811483113/364062500000000 : ℚ), (191783079749017/103437500000000 : ℚ), (1212099839657/476562500000 : ℚ)]
            pairLower := ![(13/48 : ℚ), (85/113 : ℚ), (4437/4864 : ℚ)]
            pairUpper := ![(87/142 : ℚ), (27/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5439677638603/10000000000000 : ℚ),(1359919409651/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3393894837429/5000000000000 : ℚ),(6787789674859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(275378998439/10000000000000 : ℚ),(6884474961/250000000000 : ℚ)⟩, ⟨(4570211787743/10000000000000 : ℚ),(142819118367/312500000000 : ℚ)⟩, ⟨(3883592252947/5000000000000 : ℚ),(1553436901179/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-168109073916327/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (346575422978487/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-44306906880993/324920000000000 : ℚ), (-1113484429604099/1370000000000000 : ℚ), (-4088711403659/2734375000000 : ℚ)]
            pairSlope := ![(1601601580621/2538437500000 : ℚ), (29162321496131/17125000000000 : ℚ), (6823086403659/2734375000000 : ℚ)]
            pairLower := ![(41/160 : ℚ), (121/170 : ℚ), (349/384 : ℚ)]
            pairUpper := ![(91/157 : ℚ), (13/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4944384526949/10000000000000 : ℚ),(98887690539/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(641806338849/1000000000000 : ℚ),(6418063388491/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(998270921531/2500000000000 : ℚ),(31944669489/80000000000 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2293415259249/10000000000000 : ℚ),(9173661037/40000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-13664875582573/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (139367687766989/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5461093901476337/40615000000000000 : ℚ), (-565394944719461/685000000000000 : ℚ), (-2099599410877/1367187500000 : ℚ)]
            pairSlope := ![(156625036732481/253843750000000 : ℚ), (29304291846083/17125000000000 : ℚ), (3466786910877/1367187500000 : ℚ)]
            pairLower := ![(41/160 : ℚ), (121/170 : ℚ), (349/384 : ℚ)]
            pairUpper := ![(91/157 : ℚ), (13/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244015635403/500000000000 : ℚ),(4880312708061/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6334894898499/10000000000000 : ℚ),(12669789797/20000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(3925773459229/10000000000000 : ℚ),(392577345923/1000000000000 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2231720407481/10000000000000 : ℚ),(1115860203741/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-182883635626427/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (365453341967763/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-65871910102590659/345290000000000000 : ℚ), (-46850042607932723/52310000000000000 : ℚ), (-399687246807/273437500000 : ℚ)]
            pairSlope := ![(16665121312275423/21580625000000000 : ℚ), (11829138592259989/6538750000000000 : ℚ), (673124746807/273437500000 : ℚ)]
            pairLower := ![(741/2512 : ℚ), (121/163 : ℚ), (2173/2432 : ℚ)]
            pairUpper := ![(101/156 : ℚ), (283/338 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5378930459599/10000000000000 : ℚ),(13447326149/25000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1691913620221/2500000000000 : ℚ),(1353530896177/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(370216820659/10000000000000 : ℚ),(18510841033/500000000000 : ℚ)⟩, ⟨(89463104269/200000000000 : ℚ),(4473155213451/10000000000000 : ℚ)⟩, ⟨(7378356249277/10000000000000 : ℚ),(3689178124639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(3095410771299/5000000000000 : ℚ),(6190821542599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-14889045207321/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (147188454891929/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5940101412189287/31390000000000000 : ℚ), (-1191573953145879/1307750000000000 : ℚ), (-30363938103053/20234375000000 : ℚ)]
            pairSlope := ![(745103406400353/980937500000000 : ℚ), (1488469901484423/817343750000000 : ℚ), (50598313103053/20234375000000 : ℚ)]
            pairLower := ![(741/2512 : ℚ), (121/163 : ℚ), (2173/2432 : ℚ)]
            pairUpper := ![(101/156 : ℚ), (283/338 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(531751614547/1000000000000 : ℚ),(5317516145471/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6690384313269/10000000000000 : ℚ),(669038431327/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43536758271/1250000000000 : ℚ),(348294066169/10000000000000 : ℚ)⟩, ⟨(4407008176343/10000000000000 : ℚ),(550876022043/1250000000000 : ℚ)⟩, ⟨(229279090291/312500000000 : ℚ),(7336930889313/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(6136090720631/10000000000000 : ℚ),(767011340079/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-164537187497047/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (68384101918203/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31832207844982803/195410000000000000 : ℚ), (-3036817997960989/3858000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(106862133966987/152664062500000 : ℚ), (1006393726560413/602812500000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(191/688 : ℚ), (115/164 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(52/85 : ℚ), (91/113 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4839329044029/10000000000000 : ℚ),(483932904403/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3165930644361/5000000000000 : ℚ),(6331861288723/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39283603717/1250000000000 : ℚ),(314268829737/10000000000000 : ℚ)⟩, ⟨(1917678430967/5000000000000 : ℚ),(767071372387/2000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(331656063271/1250000000000 : ℚ),(2653248506169/10000000000000 : ℚ)⟩, ⟨(2786570057611/5000000000000 : ℚ),(5573140115223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-66846069492199/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (137441143908519/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6296909943758373/39082000000000000 : ℚ), (-7705539718528007/9645000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(209622305658743/305328125000000 : ℚ), (8085679042035977/4822500000000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(191/688 : ℚ), (115/164 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(52/85 : ℚ), (91/113 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4774719249441/10000000000000 : ℚ),(2387359624721/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3123662361557/5000000000000 : ℚ),(1249464944623/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(147381699137/5000000000000 : ℚ),(11790535931/400000000000 : ℚ)⟩, ⟨(941973071207/2500000000000 : ℚ),(3767892284829/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1294425779349/5000000000000 : ℚ),(2588851558699/10000000000000 : ℚ)⟩, ⟨(5513128425997/10000000000000 : ℚ),(2756564212999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-181952316743527/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (2914243752033/1600000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-39535628137269/253750000000000 : ℚ), (-7088495680067007/6790000000000000 : ℚ), (-14874716840348637/11360000000000000 : ℚ)]
            pairSlope := ![(12628267270797/19824218750000 : ℚ), (1476695112341691/742656250000000 : ℚ), (4075227368639/1775000000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (91/113 : ℚ), (4193/4864 : ℚ)]
            pairUpper := ![(2435/4544 : ℚ), (609/704 : ℚ), (1223/1280 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5351538727749/10000000000000 : ℚ),(21406154911/40000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6745934611187/10000000000000 : ℚ),(1686483652797/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2786570057611/5000000000000 : ℚ),(5573140115223/10000000000000 : ℚ)⟩, ⟨(6697835848357/10000000000000 : ℚ),(3348917924179/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1855511864639/10000000000000 : ℚ),(5798474577/31250000000 : ℚ)⟩, ⟨(6761149055159/10000000000000 : ℚ),(169028726379/250000000000 : ℚ)⟩, ⟨(8842692358167/10000000000000 : ℚ),(1105336544771/1250000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-74059118008341/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (1173617623211/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-156002130816043/1015000000000000 : ℚ), (-516542838175513/485000000000000 : ℚ), (-15239283829927391/11360000000000000 : ℚ)]
            pairSlope := ![(98715524928059/158593750000000 : ℚ), (15210171884017/7578125000000 : ℚ), (20655542600121/8875000000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (91/113 : ℚ), (4193/4864 : ℚ)]
            pairUpper := ![(2435/4544 : ℚ), (609/704 : ℚ), (1223/1280 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2644968500297/5000000000000 : ℚ),(1057987400119/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3334140975031/5000000000000 : ℚ),(6668281950063/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5513128425997/10000000000000 : ℚ),(2756564212999/5000000000000 : ℚ)⟩, ⟨(3324153489689/5000000000000 : ℚ),(6648306979379/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(899263098039/5000000000000 : ℚ),(1798526196079/10000000000000 : ℚ)⟩, ⟨(6712321382259/10000000000000 : ℚ),(335616069113/500000000000 : ℚ)⟩, ⟨(1102821827687/1250000000000 : ℚ),(8822574621497/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-201297363120503/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (388207880900649/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1204998240495553/4610000000000000 : ℚ), (-1527104519496871/1355000000000000 : ℚ), (-64658561159561/47500000000000 : ℚ)]
            pairSlope := ![(123845158555433/144062500000000 : ℚ), (1413329834654969/677500000000000 : ℚ), (1919663210947/816406250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (94/113 : ℚ), (451/512 : ℚ)]
            pairUpper := ![(173/284 : ℚ), (39/44 : ℚ), (77/80 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5920510680013/10000000000000 : ℚ),(2960255340007/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7189034831493/10000000000000 : ℚ),(3594517415747/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(48665747033/80000000000 : ℚ),(3041609189563/5000000000000 : ℚ)⟩, ⟨(443739189493/625000000000 : ℚ),(7099827031889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1311399351769/5000000000000 : ℚ),(2622798703539/10000000000000 : ℚ)⟩, ⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩, ⟨(1803898048567/2000000000000 : ℚ),(2254872560709/2500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-16417296029741/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (156630991713339/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1199283094400829/4610000000000000 : ℚ), (-7800671652803/6775000000000 : ℚ), (-132579798923187/95000000000000 : ℚ)]
            pairSlope := ![(24406710172513/28812500000000 : ℚ), (178580425920743/84687500000000 : ℚ), (243416699851/102050781250 : ℚ)]
            pairLower := ![(13/32 : ℚ), (94/113 : ℚ), (451/512 : ℚ)]
            pairUpper := ![(173/284 : ℚ), (39/44 : ℚ), (77/80 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293166000531/500000000000 : ℚ),(5863320010621/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(889948816553/1250000000000 : ℚ),(284783621297/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(6027481385327/10000000000000 : ℚ),(376717586583/625000000000 : ℚ)⟩, ⟨(7054936311013/10000000000000 : ℚ),(3527468155507/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(255859383127/1000000000000 : ℚ),(2558593831271/10000000000000 : ℚ)⟩, ⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩, ⟨(9002269909821/10000000000000 : ℚ),(4501134954911/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-166867734975699/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (344961890862453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-196835947560441/1313125000000000 : ℚ), (-9147272774919509/9655000000000000 : ℚ), (-11972879082583/9250000000000 : ℚ)]
            pairSlope := ![(101457141021591/164140625000000 : ℚ), (45162649736853/24137500000000 : ℚ), (3294804780729/1445312500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (263/340 : ℚ), (329/384 : ℚ)]
            pairUpper := ![(5241/10048 : ℚ), (295/352 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4907874558107/10000000000000 : ℚ),(1226968639527/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6388183164119/10000000000000 : ℚ),(159704579103/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4999049589801/10000000000000 : ℚ),(2499524794901/5000000000000 : ℚ)⟩, ⟨(6587712214501/10000000000000 : ℚ),(3293856107251/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1725056166509/10000000000000 : ℚ),(172505616651/1000000000000 : ℚ)⟩, ⟨(1551651767349/2500000000000 : ℚ),(6206607069397/10000000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-67810554282727/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (138699803375331/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-310403689786439/2101000000000000 : ℚ), (-9315253993182579/9655000000000000 : ℚ), (-245275131854403/185000000000000 : ℚ)]
            pairSlope := ![(49519938920743/82070312500000 : ℚ), (113766369257343/60343750000000 : ℚ), (6678591897183/2890625000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (263/340 : ℚ), (329/384 : ℚ)]
            pairUpper := ![(5241/10048 : ℚ), (295/352 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4843611020193/10000000000000 : ℚ),(2421805510097/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(315226825853/500000000000 : ℚ),(6304536517061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(4935274197053/10000000000000 : ℚ),(2467637098527/5000000000000 : ℚ)⟩, ⟨(3268495238949/5000000000000 : ℚ),(6536990477899/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(333964236969/2000000000000 : ℚ),(834910592423/5000000000000 : ℚ)⟩, ⟨(6152026809431/10000000000000 : ℚ),(769003351179/1250000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-187508194591969/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (371244925839483/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2437165332261369/9590000000000000 : ℚ), (-287970393484633/276875000000000 : ℚ), (-16567575529135967/12290000000000000 : ℚ)]
            pairSlope := ![(252280576881001/299687500000000 : ℚ), (109847370528071/55375000000000 : ℚ), (2805190516299/1200195312500 : ℚ)]
            pairLower := ![(13/32 : ℚ), (547/680 : ℚ), (673/768 : ℚ)]
            pairUpper := ![(375/628 : ℚ), (19/22 : ℚ), (73/76 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2757473449881/5000000000000 : ℚ),(5514946899763/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429681627129/625000000000 : ℚ),(1374981206813/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(5556377151757/10000000000000 : ℚ),(2778188575879/5000000000000 : ℚ)⟩, ⟨(1750271366379/2500000000000 : ℚ),(7001085465517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(77668229719/312500000000 : ℚ),(2485383351009/10000000000000 : ℚ)⟩, ⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩, ⟨(2242410053449/2500000000000 : ℚ),(8969640213797/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-76363020671949/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (29918042276881/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-484825511980137/1918000000000000 : ℚ), (-587527156991117/553750000000000 : ℚ), (-4245642779294747/3072500000000000 : ℚ)]
            pairSlope := ![(248423593557053/299687500000000 : ℚ), (221747480678713/110750000000000 : ℚ), (56902565890791/24003906250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (547/680 : ℚ), (673/768 : ℚ)]
            pairUpper := ![(375/628 : ℚ), (19/22 : ℚ), (73/76 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2727250738283/5000000000000 : ℚ),(5454501476567/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6799555062927/10000000000000 : ℚ),(424972191433/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(687029919341/1250000000000 : ℚ),(5496239354729/10000000000000 : ℚ)⟩, ⟨(1391003001761/2000000000000 : ℚ),(3477507504403/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(605531826821/2500000000000 : ℚ),(484425461457/2000000000000 : ℚ)⟩, ⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩, ⟨(8951596268131/10000000000000 : ℚ),(2237899067033/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-172083881750813/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (351712575789489/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-385816686279/2380000000000 : ℚ), (-69694013508763959/68230000000000000 : ℚ), (-87403196026309731/71230000000000000 : ℚ)]
            pairSlope := ![(61097188962849/92968750000000 : ℚ), (167291044278423/85287500000000 : ℚ), (7673015280861/3478027343750 : ℚ)]
            pairLower := ![(5/16 : ℚ), (130/163 : ℚ), (2025/2432 : ℚ)]
            pairUpper := ![(1375/2496 : ℚ), (581/676 : ℚ), (9651/10240 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316330664983/625000000000 : ℚ),(5061290639729/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6513195847953/10000000000000 : ℚ),(3256597923977/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2714629246183/5000000000000 : ℚ),(5429258492367/10000000000000 : ℚ)⟩, ⟨(3049410828151/5000000000000 : ℚ),(6098821656303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(999601549487/5000000000000 : ℚ),(79968123959/400000000000 : ℚ)⟩, ⟨(3321922397083/5000000000000 : ℚ),(6643844794167/10000000000000 : ℚ)⟩, ⟨(1065234889177/1250000000000 : ℚ),(8521879113417/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-2798805127959/3200000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (5659788032019/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-95234747082369/595000000000000 : ℚ), (-14214502866378111/13646000000000000 : ℚ), (-89440181468516147/71230000000000000 : ℚ)]
            pairSlope := ![(14940083142543/23242187500000 : ℚ), (33759717039197279/17057500000000000 : ℚ), (46615478637463/20868164062500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (130/163 : ℚ), (2025/2432 : ℚ)]
            pairUpper := ![(1375/2496 : ℚ), (581/676 : ℚ), (9651/10240 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199914651997/400000000000 : ℚ),(2498933149963/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(803947163639/1250000000000 : ℚ),(6431577309113/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2684097645317/5000000000000 : ℚ),(1073639058127/2000000000000 : ℚ)⟩, ⟨(604322837451/1000000000000 : ℚ),(6043228374511/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1940482909797/10000000000000 : ℚ),(970241454899/5000000000000 : ℚ)⟩, ⟨(6593726819991/10000000000000 : ℚ),(824215852499/1250000000000 : ℚ)⟩, ⟨(8496674618587/10000000000000 : ℚ),(2124168654647/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-192291789030077/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (75436056541431/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-144772470223891/538000000000000 : ℚ), (-6891032212604819/6226000000000000 : ℚ), (-264214235482139/205000000000000 : ℚ)]
            pairSlope := ![(73859926020543/84062500000000 : ℚ), (401311106930669/194562500000000 : ℚ), (364117719389/160156250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (269/326 : ℚ), (219/256 : ℚ)]
            pairUpper := ![(97/156 : ℚ), (149/169 : ℚ), (609/640 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88369388341/156250000000 : ℚ),(226225634153/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1746205012533/2500000000000 : ℚ),(6984820050133/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(743966960213/1250000000000 : ℚ),(1190347136341/2000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(693086238163/2500000000000 : ℚ),(2772344952653/10000000000000 : ℚ)⟩, ⟨(889649287483/1250000000000 : ℚ),(1423438859973/2000000000000 : ℚ)⟩, ⟨(1749084358377/2000000000000 : ℚ),(4372710895943/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-78347688634037/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (152052733761401/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45055379432893/168125000000000 : ℚ), (-8797169647454769/7782500000000000 : ℚ), (-108244720630827/82000000000000 : ℚ)]
            pairSlope := ![(18207602772801/21015625000000 : ℚ), (32441996469394447/15565000000000000 : ℚ), (1107015851383/480468750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (269/326 : ℚ), (219/256 : ℚ)]
            pairUpper := ![(97/156 : ℚ), (149/169 : ℚ), (609/640 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2798131736929/5000000000000 : ℚ),(5596263473859/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1382297579649/2000000000000 : ℚ),(3455743949123/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1473704394261/2500000000000 : ℚ),(1178963515409/2000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2707257862991/10000000000000 : ℚ),(169203616437/625000000000 : ℚ)⟩, ⟨(1414502749949/2000000000000 : ℚ),(3536256874873/5000000000000 : ℚ)⟩, ⟨(436186912401/500000000000 : ℚ),(8723738248021/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-158208217720039/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (333579529333413/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-471982711566477/3032500000000000 : ℚ), (-456493673177041/493800000000000 : ℚ), (-698376482706113/575000000000000 : ℚ)]
            pairSlope := ![(24126849691191/37906250000000 : ℚ), (2843343704502193/1543125000000000 : ℚ), (1231060267091/561523437500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (251/328 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(2913/5440 : ℚ), (94/113 : ℚ), (963/1024 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4653182874117/10000000000000 : ℚ),(2326591437059/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6177398691359/10000000000000 : ℚ),(38608741821/62500000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4855787468483/10000000000000 : ℚ),(1213946867121/2500000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(925917481303/5000000000000 : ℚ),(1851834962607/10000000000000 : ℚ)⟩, ⟨(48665747033/80000000000 : ℚ),(3041609189563/5000000000000 : ℚ)⟩, ⟨(1694381059139/2000000000000 : ℚ),(529494080981/625000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-64228145296599/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (133990971826899/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-37246682310517/242600000000000 : ℚ), (-1452084479042231/1543125000000000 : ℚ), (-1429041128567533/1150000000000000 : ℚ)]
            pairSlope := ![(4714880621113/7581250000000 : ℚ), (2863708751443291/1543125000000000 : ℚ), (623136792479/280761718750 : ℚ)]
            pairLower := ![(5/16 : ℚ), (251/328 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(2913/5440 : ℚ), (94/113 : ℚ), (963/1024 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4587724664041/10000000000000 : ℚ),(2293862332021/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1522624679851/2500000000000 : ℚ),(1218099743881/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(4791259174473/10000000000000 : ℚ),(2395629587237/5000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(897448142247/5000000000000 : ℚ),(358979256899/2000000000000 : ℚ)⟩, ⟨(6027481385327/10000000000000 : ℚ),(376717586583/625000000000 : ℚ)⟩, ⟨(2111482165351/2500000000000 : ℚ),(1689185732281/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-35905677521871/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (361217377206297/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1439140262995049/5510000000000000 : ℚ), (-15400796479925113/15110000000000000 : ℚ), (-610804567651433/478000000000000 : ℚ)]
            pairSlope := ![(29587602251301/34437500000000 : ℚ), (369962001577141/188875000000000 : ℚ), (4222731326591/1867187500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (523/656 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(207/340 : ℚ), (97/113 : ℚ), (1155/1216 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5280246694391/10000000000000 : ℚ),(660030836799/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1337842137801/2000000000000 : ℚ),(3344605344503/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(5423931469181/10000000000000 : ℚ),(2711965734591/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(327368485871/1250000000000 : ℚ),(2618947886969/10000000000000 : ℚ)⟩, ⟨(413858522021/625000000000 : ℚ),(6621736352337/10000000000000 : ℚ)⟩, ⟨(543914607429/625000000000 : ℚ),(1740526743773/2000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-73054372702749/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (145432517767141/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-716145331659037/2755000000000000 : ℚ), (-47114315507372713/45330000000000000 : ℚ), (-781871263106901/597500000000000 : ℚ)]
            pairSlope := ![(14577128910451/17218750000000 : ℚ), (1399801676922257/708281250000000 : ℚ), (21393790522017/9335937500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (523/656 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(207/340 : ℚ), (97/113 : ℚ), (1155/1216 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2609084739383/5000000000000 : ℚ),(5218169478767/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1322113797883/2000000000000 : ℚ),(826321123677/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2681415345243/5000000000000 : ℚ),(5362830690487/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2554767767161/10000000000000 : ℚ),(1277383883581/5000000000000 : ℚ)⟩, ⟨(3285689757901/5000000000000 : ℚ),(6571379515803/10000000000000 : ℚ)⟩, ⟨(8680267829903/10000000000000 : ℚ),(542516739369/625000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-211589903450613/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (400590037978857/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5076597981839883/16130000000000000 : ℚ), (-13381695378263/12400000000000 : ℚ), (-9191924499244377/6107500000000000 : ℚ)]
            pairSlope := ![(490132462278813/504062500000000 : ℚ), (1023678558343199/503750000000000 : ℚ), (11938804516607/4771484375000 : ℚ)]
            pairLower := ![(41/96 : ℚ), (91/113 : ℚ), (9057/9728 : ℚ)]
            pairUpper := ![(377/568 : ℚ), (39/44 : ℚ), (157/160 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1555808113607/2500000000000 : ℚ),(6223232454429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1483666807329/2000000000000 : ℚ),(3709167018323/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(201100930271/2000000000000 : ℚ),(251376162839/2500000000000 : ℚ)⟩, ⟨(2786570057611/5000000000000 : ℚ),(5573140115223/10000000000000 : ℚ)⟩, ⟨(8245066745513/10000000000000 : ℚ),(4122533372757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(826649005889/2500000000000 : ℚ),(3306596023557/10000000000000 : ℚ)⟩, ⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩, ⟨(9501783010419/10000000000000 : ℚ),(475089150521/500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-86363362099501/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (161776169401297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2535394646316473/8065000000000000 : ℚ), (-170756933303083/155000000000000 : ℚ), (-18882204621927683/12215000000000000 : ℚ)]
            pairSlope := ![(484765049707311/504062500000000 : ℚ), (1033992067906567/503750000000000 : ℚ), (24265647640253/9542968750000 : ℚ)]
            pairLower := ![(41/96 : ℚ), (91/113 : ℚ), (9057/9728 : ℚ)]
            pairUpper := ![(377/568 : ℚ), (39/44 : ℚ), (157/160 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3084405789267/5000000000000 : ℚ),(1233762315707/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7353462245513/10000000000000 : ℚ),(3676731122757/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(481814337683/5000000000000 : ℚ),(963628675367/10000000000000 : ℚ)⟩, ⟨(5513128425997/10000000000000 : ℚ),(2756564212999/5000000000000 : ℚ)⟩, ⟨(4107827711351/5000000000000 : ℚ),(8215655422703/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3239520927513/10000000000000 : ℚ),(1619760463757/5000000000000 : ℚ)⟩, ⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩, ⟨(9492794772189/10000000000000 : ℚ),(949279477219/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-225712545490141/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (417222796503087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-879654741647161/2126000000000000 : ℚ), (-13381695378263/12400000000000 : ℚ), (-1062518321767/655273437500 : ℚ)]
            pairSlope := ![(38063024320887/33218750000000 : ℚ), (1023678558343199/503750000000000 : ℚ), (1717791759267/655273437500 : ℚ)]
            pairLower := ![(31/64 : ℚ), (91/113 : ℚ), (18785/19456 : ℚ)]
            pairUpper := ![(51/71 : ℚ), (39/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82982553489/125000000000 : ℚ),(6638604279121/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(772634808339/1000000000000 : ℚ),(7726348083391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(2786570057611/5000000000000 : ℚ),(5573140115223/10000000000000 : ℚ)⟩, ⟨(9095899074069/10000000000000 : ℚ),(909589907407/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1023250445961/2500000000000 : ℚ),(818600356769/2000000000000 : ℚ)⟩, ⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-18447602771001/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (168694947819123/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-88291661991643/212600000000000 : ℚ), (-170756933303083/155000000000000 : ℚ), (-10928192607507/6552734375000 : ℚ)]
            pairSlope := ![(94558568057623/83046875000000 : ℚ), (1033992067906567/503750000000000 : ℚ), (17480926982507/6552734375000 : ℚ)]
            pairLower := ![(31/64 : ℚ), (91/113 : ℚ), (18785/19456 : ℚ)]
            pairUpper := ![(51/71 : ℚ), (39/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(658842956107/1000000000000 : ℚ),(6588429561071/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1916988043399/2500000000000 : ℚ),(7667952173597/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(5513128425997/10000000000000 : ℚ),(2756564212999/5000000000000 : ℚ)⟩, ⟨(4539975605723/5000000000000 : ℚ),(9079951211447/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4025849405877/10000000000000 : ℚ),(2012924702939/5000000000000 : ℚ)⟩, ⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-193584441819367/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (378774751270149/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15939093879752487/55595000000000000 : ℚ), (-9147272774919509/9655000000000000 : ℚ), (-3305169046391/2148437500000 : ℚ)]
            pairSlope := ![(15889798564007/17373437500000 : ℚ), (45162649736853/24137500000000 : ℚ), (5453606546391/2148437500000 : ℚ)]
            pairLower := ![(133/320 : ℚ), (263/340 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(100/157 : ℚ), (295/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5693660053509/10000000000000 : ℚ),(569366005351/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7014347245743/10000000000000 : ℚ),(438396702859/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩, ⟨(4999049589801/10000000000000 : ℚ),(2499524794901/5000000000000 : ℚ)⟩, ⟨(4091065575601/5000000000000 : ℚ),(8182131151203/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2958495673453/10000000000000 : ℚ),(1479247836727/5000000000000 : ℚ)⟩, ⟨(1551651767349/2500000000000 : ℚ),(6206607069397/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-78884155913231/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (152714458392243/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-31784588032442471/111190000000000000 : ℚ), (-9315253993182579/9655000000000000 : ℚ), (-3396199887029/2148437500000 : ℚ)]
            pairSlope := ![(313737452854987/347468750000000 : ℚ), (113766369257343/60343750000000 : ℚ), (5544637387029/2148437500000 : ℚ)]
            pairLower := ![(133/320 : ℚ), (263/340 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(100/157 : ℚ), (295/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5634582565229/10000000000000 : ℚ),(563458256523/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1735391572639/2500000000000 : ℚ),(6941566290557/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩, ⟨(4935274197053/10000000000000 : ℚ),(2467637098527/5000000000000 : ℚ)⟩, ⟨(1018973442207/1250000000000 : ℚ),(8151787537657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(289251723839/1000000000000 : ℚ),(2892517238391/10000000000000 : ℚ)⟩, ⟨(6152026809431/10000000000000 : ℚ),(769003351179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-42368542892747/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (400891331851497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20288828018788057/49977500000000000 : ℚ), (-287970393484633/276875000000000 : ℚ), (-1447372076923/927734375000 : ℚ)]
            pairSlope := ![(87655781539433/78089843750000 : ℚ), (109847370528071/55375000000000 : ℚ), (2375106451923/927734375000 : ℚ)]
            pairLower := ![(317/640 : ℚ), (547/680 : ℚ), (1441/1536 : ℚ)]
            pairUpper := ![(109/157 : ℚ), (19/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6230668072461/10000000000000 : ℚ),(3115334036231/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1484782710561/2000000000000 : ℚ),(3711956776403/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60011442983/400000000000 : ℚ),(93767879661/625000000000 : ℚ)⟩, ⟨(5556377151757/10000000000000 : ℚ),(2778188575879/5000000000000 : ℚ)⟩, ⟨(8416595698717/10000000000000 : ℚ),(4208297849359/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3733554394051/10000000000000 : ℚ),(933388598513/2500000000000 : ℚ)⟩, ⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-86468462488153/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (161901425428303/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4070428708826481/9995500000000000 : ℚ), (-587527156991117/553750000000000 : ℚ), (-2975218411379/1855468750000 : ℚ)]
            pairSlope := ![(10879880442879/9761230468750 : ℚ), (221747480678713/110750000000000 : ℚ), (4830687161379/1855468750000 : ℚ)]
            pairLower := ![(317/640 : ℚ), (547/680 : ℚ), (1441/1536 : ℚ)]
            pairUpper := ![(109/157 : ℚ), (19/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193009960911/312500000000 : ℚ),(6176318749153/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3679577850643/5000000000000 : ℚ),(7359155701287/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(289699695223/2000000000000 : ℚ),(362124619029/2500000000000 : ℚ)⟩, ⟨(687029919341/1250000000000 : ℚ),(5496239354729/10000000000000 : ℚ)⟩, ⟨(4194885473103/5000000000000 : ℚ),(8389770946207/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3666053725619/10000000000000 : ℚ),(183302686281/500000000000 : ℚ)⟩, ⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-206511288428607/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (394508924277273/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-53525398297861729/154550000000000000 : ℚ), (-24504357763916721/23170000000000000 : ℚ), (-2642740135475657/1807500000000000 : ℚ)]
            pairSlope := ![(2487088571968689/2414843750000000 : ℚ), (23248783844573703/11585000000000000 : ℚ), (6940698048187/2824218750000 : ℚ)]
            pairLower := ![(2241/5024 : ℚ), (130/163 : ℚ), (4457/4864 : ℚ)]
            pairUpper := ![(71/104 : ℚ), (149/169 : ℚ), (1249/1280 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6073861424369/10000000000000 : ℚ),(607386142437/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7305720819949/10000000000000 : ℚ),(146114416399/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(565365123483/5000000000000 : ℚ),(1130730246967/10000000000000 : ℚ)⟩, ⟨(2714629246183/5000000000000 : ℚ),(5429258492367/10000000000000 : ℚ)⟩, ⟨(7898279224833/10000000000000 : ℚ),(3949139612417/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(889649287483/1250000000000 : ℚ),(1423438859973/2000000000000 : ℚ)⟩, ⟨(374379152557/400000000000 : ℚ),(4679739406963/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-84252540514251/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (159248680769519/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4868634358151083/14050000000000000 : ℚ), (-200046144466139/185360000000000 : ℚ), (-21703558595288597/14460000000000000 : ℚ)]
            pairSlope := ![(111995787589309/109765625000000 : ℚ), (46948860593130717/23170000000000000 : ℚ), (1127967487967/451875000000 : ℚ)]
            pairLower := ![(2241/5024 : ℚ), (130/163 : ℚ), (4457/4864 : ℚ)]
            pairUpper := ![(71/104 : ℚ), (149/169 : ℚ), (1249/1280 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6018038608159/10000000000000 : ℚ),(37612741301/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3619288199307/5000000000000 : ℚ),(1447715279723/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(271499247139/2500000000000 : ℚ),(1085996988557/10000000000000 : ℚ)⟩, ⟨(2684097645317/5000000000000 : ℚ),(1073639058127/2000000000000 : ℚ)⟩, ⟨(7863844850517/10000000000000 : ℚ),(3931922425259/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(1414502749949/2000000000000 : ℚ),(3536256874873/5000000000000 : ℚ)⟩, ⟨(4674006298921/5000000000000 : ℚ),(9348012597843/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-223940284923859/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (415157138783829/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-16914963672041957/36170000000000000 : ℚ), (-24504357763916721/23170000000000000 : ℚ), (-3189469267153/1987304687500 : ℚ)]
            pairSlope := ![(174242007612309/141289062500000 : ℚ), (23248783844573703/11585000000000000 : ℚ), (5176773954653/1987304687500 : ℚ)]
            pairLower := ![(5153/10048 : ℚ), (130/163 : ℚ), (9321/9728 : ℚ)]
            pairUpper := ![(29/39 : ℚ), (149/169 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6586478968347/10000000000000 : ℚ),(1646619742087/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7688095162663/10000000000000 : ℚ),(961011895333/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(164796275971/1000000000000 : ℚ),(1647962759711/10000000000000 : ℚ)⟩, ⟨(2714629246183/5000000000000 : ℚ),(5429258492367/10000000000000 : ℚ)⟩, ⟨(8910152851651/10000000000000 : ℚ),(2227538212913/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(889649287483/1250000000000 : ℚ),(1423438859973/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-18300083388067/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (167835242008709/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-212682132629939421/452125000000000000 : ℚ), (-200046144466139/185360000000000 : ℚ), (-13119256256647/7949218750000 : ℚ)]
            pairSlope := ![(17350977342946923/14128906250000000 : ℚ), (46948860593130717/23170000000000000 : ℚ), (21068475006647/7949218750000 : ℚ)]
            pairLower := ![(5153/10048 : ℚ), (130/163 : ℚ), (9321/9728 : ℚ)]
            pairUpper := ![(29/39 : ℚ), (149/169 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1307148813433/2000000000000 : ℚ),(3267872033583/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7628874636759/10000000000000 : ℚ),(190721865919/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(398461557197/2500000000000 : ℚ),(1593846228789/10000000000000 : ℚ)⟩, ⟨(2684097645317/5000000000000 : ℚ),(1073639058127/2000000000000 : ℚ)⟩, ⟨(4445566447193/5000000000000 : ℚ),(8891132894387/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(1414502749949/2000000000000 : ℚ),(3536256874873/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-38300140095071/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (376202528113131/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7186516000732161/22497500000000000 : ℚ), (-11106858021349129/11510000000000000 : ℚ), (-1077077454228993/740000000000000 : ℚ)]
            pairSlope := ![(550728273164477/562437500000000 : ℚ), (2727213726296983/1438750000000000 : ℚ), (14168064501631/5781250000000 : ℚ)]
            pairLower := ![(595/1376 : ℚ), (251/328 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(451/680 : ℚ), (97/113 : ℚ), (2371/2432 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5632373543391/10000000000000 : ℚ),(176011673231/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(870839185447/1250000000000 : ℚ),(6966713483577/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(519871536809/5000000000000 : ℚ),(1039743073619/10000000000000 : ℚ)⟩, ⟨(4855787468483/10000000000000 : ℚ),(1213946867121/2500000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3299913825319/10000000000000 : ℚ),(82497845633/250000000000 : ℚ)⟩, ⟨(413858522021/625000000000 : ℚ),(6621736352337/10000000000000 : ℚ)⟩, ⟨(4668566608469/5000000000000 : ℚ),(9337133216939/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-78019409776277/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (151646993903009/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3589902904528993/11248750000000000 : ℚ), (-6789067062331141/6906000000000000 : ℚ), (-442239586989601/296000000000000 : ℚ)]
            pairSlope := ![(544788454272037/562437500000000 : ℚ), (8247297541377257/4316250000000000 : ℚ), (28779187078649/11562500000000 : ℚ)]
            pairLower := ![(595/1376 : ℚ), (251/328 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(451/680 : ℚ), (97/113 : ℚ), (2371/2432 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2786407492009/5000000000000 : ℚ),(5572814984019/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6893045177409/10000000000000 : ℚ),(689304517741/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(498529619959/5000000000000 : ℚ),(997059239919/10000000000000 : ℚ)⟩, ⟨(4791259174473/10000000000000 : ℚ),(2395629587237/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3232853169899/10000000000000 : ℚ),(32328531699/100000000000 : ℚ)⟩, ⟨(3285689757901/5000000000000 : ℚ),(6571379515803/10000000000000 : ℚ)⟩, ⟨(2331320394689/2500000000000 : ℚ),(9325281578757/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-207758048566861/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (396006871872987/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-222402401051403951/526970000000000000 : ℚ), (-11106858021349129/11510000000000000 : ℚ), (-688522072757/429687500000 : ℚ)]
            pairSlope := ![(381066827674707/329356250000000 : ℚ), (2727213726296983/1438750000000000 : ℚ), (1118209572757/429687500000 : ℚ)]
            pairLower := ![(1355/2752 : ℚ), (251/328 : ℚ), (245/256 : ℚ)]
            pairUpper := ![(61/85 : ℚ), (97/113 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30552654201/50000000000 : ℚ),(6110530840201/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45834128689/62500000000 : ℚ),(7333460590241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1476336432491/10000000000000 : ℚ),(369084108123/2500000000000 : ℚ)⟩, ⟨(4855787468483/10000000000000 : ℚ),(1213946867121/2500000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(413858522021/625000000000 : ℚ),(6621736352337/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-16954128504549/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (159871165895617/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-223292234049914941/526970000000000000 : ℚ), (-6789067062331141/6906000000000000 : ℚ), (-88500593113/53710937500 : ℚ)]
            pairSlope := ![(189379532625749/164678125000000 : ℚ), (8247297541377257/4316250000000000 : ℚ), (142211530613/53710937500 : ℚ)]
            pairLower := ![(1355/2752 : ℚ), (251/328 : ℚ), (245/256 : ℚ)]
            pairUpper := ![(61/85 : ℚ), (97/113 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75688073681/125000000000 : ℚ),(6055045894481/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7266871177073/10000000000000 : ℚ),(3633435588537/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(356237709049/2500000000000 : ℚ),(1424950836197/10000000000000 : ℚ)⟩, ⟨(4791259174473/10000000000000 : ℚ),(2395629587237/5000000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(3285689757901/5000000000000 : ℚ),(6571379515803/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![0,0,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1/8,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1/8,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1/8,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart017
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![15/16,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,0,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1/8,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart014.checkedPacket, HlawkaHalfFarEta12CoverPart017.checkedPacket⟩

#print axioms solution
