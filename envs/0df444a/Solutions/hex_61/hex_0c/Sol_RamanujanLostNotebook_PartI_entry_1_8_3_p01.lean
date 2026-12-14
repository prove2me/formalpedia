-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_8_3_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:46:11.066606+00:00
-- url     : https://prove2.me/submissions/e6654c93-26cd-4da6-8ee7-e36da7c35af9

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Theorems.hex_61.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_1_8_2_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_8_3_p01`

Title: Square-root argument from k.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.3, p. 36, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open scoped BigOperators Topology

noncomputable section

/-- The cubic `F_u(a) = a^3 u^2 + a^2 + a u^3 - u` is strictly increasing on
the positive reals. -/
private lemma cubic_strictMono (u : ℝ) (hu : 0 < u) :
    StrictMonoOn (fun a : ℝ => a^3*u^2 + a^2 + a*u^3 - u) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hfac : (y^3*u^2 + y^2 + y*u^3 - u) - (x^3*u^2 + x^2 + x*u^3 - u)
      = (y-x)*(u^2*(y^2+y*x+x^2) + (y+x) + u^3) := by ring
  have hpos : 0 < u^2*(y^2+y*x+x^2) + (y+x) + u^3 := by
    have hyx : 0 < y^2+y*x+x^2 := by positivity
    positivity
  have hprod : 0 < (y-x)*(u^2*(y^2+y*x+x^2) + (y+x) + u^3) :=
    mul_pos (sub_pos.mpr hxy) hpos
  linarith

/-- Real core of Entry 1.8.3. With `u = R q`, `a = R (sqrt q)`, `k = k q`,
`x = sqrt k`, `y = sqrt (1+k-k^2)`, `g = 1+k`, `h = 1-k`,
`m = g/(x+y)`, `e = k^(1/10)`, `b = e*h^(1/5)/g^(1/5)`, `a' = b*m`,
the cubic root `a` equals `a'`. -/
private lemma key (u a k x y g h m e b a' : ℝ)
    (hu : 0 < u) (ha : 0 < a) (hk0 : 0 < k) (hk1 : k < 1)
    (hu5 : u^5 = k*h^2/g^2)
    (hx : x = Real.sqrt k) (hy : y = Real.sqrt (1+k-k^2))
    (hg : g = 1+k) (hh : h = 1-k)
    (hm : m = g/(x+y)) (he : e = k^((1:ℝ)/10))
    (hb : b = e*h^((1:ℝ)/5)/g^((1:ℝ)/5))
    (ha' : a' = b*m)
    (hF : a^3*u^2 + a^2 + a*u^3 - u = 0) :
    a = a' := by
  have hx2 : x^2 = k := by rw [hx]; exact Real.sq_sqrt hk0.le
  have hy2 : y^2 = 1+k-k^2 := by
    rw [hy]; exact Real.sq_sqrt (by nlinarith [hk0, hk1])
  have hxpos : 0 < x := by rw [hx]; exact Real.sqrt_pos.2 hk0
  have hypos : 0 < y := by
    rw [hy]; exact Real.sqrt_pos.2 (by nlinarith [hk0, hk1])
  have hgpos : 0 < g := by rw [hg]; linarith
  have hhpos : 0 < h := by rw [hh]; linarith
  have hmpos : 0 < m := by rw [hm]; positivity
  have hepos : 0 < e := by rw [he]; exact Real.rpow_pos_of_pos hk0 _
  have hbpos : 0 < b := by rw [hb]; positivity
  have ha'pos : 0 < a' := by rw [ha']; positivity
  -- the fifth powers of the radical pieces
  have hk_pow : (k^((1:ℝ)/10))^10 = k := by
    rw [← Real.rpow_mul_natCast hk0.le ((1:ℝ)/10) 10]
    norm_num
  have hh_pow : (h^((1:ℝ)/5))^10 = h^2 := by
    rw [← Real.rpow_mul_natCast hhpos.le ((1:ℝ)/5) 10]
    norm_num
  have hg_pow : (g^((1:ℝ)/5))^10 = g^2 := by
    rw [← Real.rpow_mul_natCast hgpos.le ((1:ℝ)/5) 10]
    norm_num
  have hb10 : b^10 = k*h^2/g^2 := by
    rw [hb, he, div_pow, mul_pow, hk_pow, hh_pow, hg_pow]
  have hb2 : b^2 = u := by
    have hb10u : b^10 = u^5 := by rw [hb10, hu5]
    have hpow : (b^2)^5 = u^5 := by
      rw [← pow_mul, show 2*5 = 10 by norm_num, hb10u]
    exact (pow_left_inj₀ (sq_nonneg b) hu.le (by norm_num : (5:ℕ) ≠ 0)).mp hpow
  have hb5 : b^5 = x*h/g := by
    have hb5pos : 0 < b^5 := pow_pos hbpos 5
    have hxhgpos : 0 < x*h/g := by positivity
    have hsq : (b^5)^2 = (x*h/g)^2 := by
      rw [← pow_mul, show 5*2 = 10 by norm_num, hb10]
      rw [div_pow, mul_pow, hx2]
    exact (pow_left_inj₀ hb5pos.le hxhgpos.le (by norm_num : (2:ℕ) ≠ 0)).mp hsq
  have hgb5 : g*b^5 = x*h := by
    rw [hb5]
    field_simp [hgpos.ne']
  -- the quadratic relation for the radical ratio
  have hquad : h*m^2 + 2*x*m - g = 0 := by
    have hdiff : y^2 - x^2 = g*h := by
      rw [hy2, hx2, hg, hh]; ring
    have hxypos : 0 < x+y := by positivity
    have hm_eq : h*m = y - x := by
      rw [hm]
      field_simp [hxypos.ne']
      nlinarith [hdiff]
    have hyeq : y = x + h*m := by linarith
    have hsq : y^2 = (x + h*m)^2 := by rw [hyeq]
    have hsq' : y^2 = x^2 + 2*x*(h*m) + (h*m)^2 := by rw [hsq]; ring
    rw [hsq'] at hdiff
    have hcalc : h*(2*x*m + h*m^2) = h*g := by
      linear_combination hdiff
    have hlin : 2*x*m + h*m^2 = g := mul_left_cancel₀ hhpos.ne' hcalc
    linarith
  -- the factored polynomial
  have hpoly : g*(m^2-1) + x*h*(m^3+m) = (h*m^2+2*x*m-g)*(x*m+1) := by
    rw [hg, hh]
    linear_combination (-2 * m^2) * hx2
  -- the candidate satisfies the cubic
  have hF' : (b*m)^3*u^2 + (b*m)^2 + (b*m)*u^3 - u = 0 := by
    have hmul : g * ((b*m)^3*u^2 + (b*m)^2 + (b*m)*u^3 - u) = 0 := by
      rw [← hb2]
      calc g * ((b*m)^3*(b^2)^2 + (b*m)^2 + (b*m)*(b^2)^3 - b^2)
          = b^2 * (g*(m^2-1) + g*b^5*(m^3+m)) := by ring
        _ = b^2 * (g*(m^2-1) + x*h*(m^3+m)) := by rw [hgb5]
        _ = b^2 * ((h*m^2+2*x*m-g)*(x*m+1)) := by rw [hpoly]
        _ = 0 := by rw [hquad]; ring
    rcases mul_eq_zero.mp hmul with hg0 | hF0
    · linarith
    · exact hF0
  exact (cubic_strictMono u hu).injOn ha ha'pos (by rw [ha', hF, hF'])

/-- The radical expression `a'` equals the literal right-hand side of Entry 1.8.3. -/
private lemma target_eq (k x y g h m e b a' : ℝ)
    (hk0 : 0 < k) (hk1 : k < 1)
    (hx : x = Real.sqrt k) (hy : y = Real.sqrt (1+k-k^2))
    (hg : g = 1+k) (hh : h = 1-k)
    (hm : m = g/(x+y)) (he : e = k^((1:ℝ)/10))
    (hb : b = e*h^((1:ℝ)/5)/g^((1:ℝ)/5))
    (ha' : a' = b*m) :
    a' = (k^((1:ℝ)/10) * (1+k)^((4:ℝ)/5) * (1-k)^((1:ℝ)/5)) /
        (Real.sqrt k + Real.sqrt (1+k-k^2)) := by
  have hgpos : 0 < g := by rw [hg]; linarith
  have hhpos : 0 < h := by rw [hh]; linarith
  have hxpos : 0 < x := by rw [hx]; exact Real.sqrt_pos.2 hk0
  have hypos : 0 < y := by
    rw [hy]; exact Real.sqrt_pos.2 (by nlinarith [hk0, hk1])
  have hden : x+y ≠ 0 := by positivity
  have hg5 : g^((1:ℝ)/5) * g^((4:ℝ)/5) = g := by
    rw [← Real.rpow_add hgpos]
    norm_num
  have hg5ne : g^((1:ℝ)/5) ≠ 0 :=
    (Real.rpow_pos_of_pos hgpos _).ne'
  have hgdiv : g / g^((1:ℝ)/5) = g^((4:ℝ)/5) := by
    rw [div_eq_iff hg5ne]
    rw [mul_comm (g^((4:ℝ)/5)) (g^((1:ℝ)/5)), hg5]
  calc a' = b*m := ha'
    _ = e*h^((1:ℝ)/5)/g^((1:ℝ)/5) * (g/(x+y)) := by rw [hb, hm]
    _ = e*h^((1:ℝ)/5) * (g/g^((1:ℝ)/5)) / (x+y) := by
          field_simp [hden, hg5ne]
    _ = e*h^((1:ℝ)/5)*g^((4:ℝ)/5)/(x+y) := by rw [hgdiv]
    _ = (k^((1:ℝ)/10) * (1+k)^((4:ℝ)/5) * (1-k)^((1:ℝ)/5)) /
          (Real.sqrt k + Real.sqrt (1+k-k^2)) := by
          rw [he, hg, hh, hx, hy]
          ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open scoped BigOperators Topology
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) :
    (ch1R (((Real.log q : ℂ) / 2))) = (((((Real.rpow (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))).re ((1 / 10) : ℝ) : ℝ) : ℂ) * ((Real.rpow ((1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))).re ((4 / 5) : ℝ) : ℝ) : ℂ)) * ((Real.rpow ((1 - ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))).re ((1 / 5) : ℝ) : ℝ) : ℂ)) / ((ch1SquareRoot (((ch1R ((Real.log q : ℂ))) *
        ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) + (ch1SquareRoot (((1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)))))) := by
  set u : ℝ := R q with hu_def
  set aa : ℝ := R (Real.sqrt q) with ha_def
  set kk : ℝ := T1RRAnalytic.k q with hk_def
  set x : ℝ := Real.sqrt kk with hx_def
  set y : ℝ := Real.sqrt (1+kk-kk^2) with hy_def
  set g : ℝ := 1+kk with hg_def
  set h : ℝ := 1-kk with hh_def
  set m : ℝ := g/(x+y) with hm_def
  set e : ℝ := kk^((1:ℝ)/10) with he_def
  set b : ℝ := e*h^((1:ℝ)/5)/g^((1:ℝ)/5) with hb_def
  set aa' : ℝ := b*m with ha'_def
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.2 h0
  have hsqrt_lt : Real.sqrt q < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    simpa using h1
  have hu : 0 < u := by rw [hu_def]; exact T1RRAnalytic.R_pos q h0 h1
  have ha : 0 < aa := by
    rw [ha_def]; exact T1RRAnalytic.R_pos (Real.sqrt q) hsqrt_pos hsqrt_lt
  have hk0 : 0 < kk := by rw [hk_def]; exact T1RRAnalytic.k_pos q h0 h1
  have hk1 : kk < 1 := by rw [hk_def]; exact T1RRAnalytic.k_lt_one q h0 h1
  have hu5 : u^5 = kk*h^2/g^2 := by
    have hpart := T1RRAnalytic.part01 q h0 h1
    rw [← hu_def, ← hk_def, ← hh_def, ← hg_def] at hpart
    rw [hpart, mul_pow]
    rw [← Real.rpow_mul_natCast hk0.le ((1:ℝ)/5) 5]
    rw [← Real.rpow_mul_natCast (div_nonneg (by linarith : 0 ≤ h)
      (by linarith : 0 ≤ g)) ((2:ℝ)/5) 5]
    norm_num
    rw [div_pow]
    ring
  have hF : aa^3*u^2 + aa^2 + aa*u^3 - u = 0 := by
    have h3210 := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a
      (Real.sqrt q) hsqrt_pos hsqrt_lt
    rw [Real.sq_sqrt h0.le] at h3210
    rw [ha_def, hu_def]
    have hden : R q + (R (Real.sqrt q))^2 ≠ 0 := by positivity
    have hh := (div_eq_iff hden).mp h3210
    nlinarith
  have hkey : aa = aa' :=
    key u aa kk x y g h m e b aa' hu ha hk0 hk1 hu5
      rfl rfl rfl rfl rfl rfl rfl rfl hF
  have htarget : aa' = (kk^((1:ℝ)/10) * (1+kk)^((4:ℝ)/5) *
      (1-kk)^((1:ℝ)/5)) / (Real.sqrt kk + Real.sqrt (1+kk-kk^2)) :=
    target_eq kk x y g h m e b aa' hk0 hk1 rfl rfl rfl rfl rfl rfl rfl rfl
  have hreal : aa = (kk^((1:ℝ)/10) * (1+kk)^((4:ℝ)/5) *
      (1-kk)^((1:ℝ)/5)) / (x+y) := hkey.trans htarget
  have hR_half : ch1R ((Real.log q : ℂ)/2) = (aa:ℂ) := by
    have hlog : (Real.log q : ℂ)/2 = (Real.log (Real.sqrt q) : ℂ) := by
      rw [Real.log_sqrt h0.le]
      push_cast
      ring
    rw [hlog, ha_def]
    exact e182_R_bridge (Real.sqrt q) hsqrt_pos hsqrt_lt
  have hkbridge : ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2 = (kk:ℂ) := by
    rw [hk_def]; exact e182_k_bridge q h0 h1
  have hKre : (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2).re = kk := by
    rw [hkbridge]; simp
  have h1Kre : (1 + (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2)).re = 1+kk := by
    rw [hkbridge]; simp
  have hmKre : (1 - (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2)).re = 1-kk := by
    rw [hkbridge]; simp
  have hSqrtK : ch1SquareRoot (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2) = (x:ℂ) := by
    rw [hkbridge, hx_def]
    exact e191c_sqrt kk hk0.le
  have hSqrtY : ch1SquareRoot ((1 + (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2)) -
      (ch1R (Real.log q : ℂ) * (ch1R (2 * (Real.log q : ℂ)))^2)^2) = (y:ℂ) := by
    rw [hkbridge, hy_def]
    have harg : (1 + (kk:ℂ) - (kk:ℂ)^2) = ((1+kk-kk^2 : ℝ):ℂ) := by
      push_cast; ring
    rw [harg]
    exact e191c_sqrt (1+kk-kk^2) (by nlinarith [hk0, hk1])
  rw [hR_half, hKre, h1Kre, hmKre, hSqrtK, hSqrtY]
  rw [hreal]
  push_cast
  simp only [Real.rpow_eq_pow]
