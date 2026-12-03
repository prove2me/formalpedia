-- Prove2me | solution 1 for DRSub4633.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T05:03:43.250507+00:00
-- url     : https://prove2.me/submissions/8aa482f6-f103-4109-bd59-0513f16a8320

import Mathlib
import Definitions.hex_ca.hex_71.Def_DRSub4633_PqPrefix

namespace KateDRSub

noncomputable def profile (b U L q : ℝ) : ℝ := (1+q/b)*((b+1-q)*U+L)

theorem profile_square (b U L q : ℝ) (hb : 0 < b) (hU : 0 < U) :
    4*b*U*profile b U L q =
      ((2*b+1)*U+L)^2-(2*U*q-U-L)^2 := by
  unfold profile
  field_simp [ne_of_gt hb]
  <;> ring

theorem profile_max (b U L q : ℝ) (hb : 0 < b) (hU : 0 < U) :
    profile b U L q ≤ ((2*b+1)*U+L)^2/(4*b*U) := by
  apply (le_div_iff₀ (show 0 < 4*b*U by positivity)).2
  have h := profile_square b U L q hb hU
  nlinarith only [h,sq_nonneg (2*U*q-U-L)]

theorem profile_max_attained (b U L : ℝ) (hb : 0 < b) (hU : 0 < U) :
    profile b U L ((U+L)/(2*U)) = ((2*b+1)*U+L)^2/(4*b*U) := by
  apply (eq_div_iff (show 4*b*U ≠ 0 by positivity)).2
  have h := profile_square b U L ((U+L)/(2*U)) hb hU
  have hz : 2*U*((U+L)/(2*U))-U-L=0 := by
    field_simp [ne_of_gt hU]
    <;> ring
  rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  nlinarith only [h]

theorem prefix_iff (b U L C : ℝ) (hb : 0 < b) (hU : 0 < U) :
    (∀ q : ℝ, profile b U L q ≤ C) ↔ ((2*b+1)*U+L)^2 ≤ 4*b*U*C := by
  constructor
  · intro h
    have hh := h ((U+L)/(2*U))
    rw [profile_max_attained b U L hb hU] at hh
    have hh' := (div_le_iff₀ (show 0 < 4*b*U by positivity)).1 hh
    simpa [mul_comm] using hh'
  · intro h q
    exact (profile_max b U L q hb hU).trans
      ((div_le_iff₀ (show 0 < 4*b*U by positivity)).2 (by nlinarith only [h]))

end KateDRSub


namespace KateDRSub
noncomputable def b : ℝ := 217763/250000
noncomputable def gam : ℝ := 1+b+1/(4*b)
set_option maxHeartbeats 4000000
noncomputable def U0 (x : ℝ) : ℝ := (0:ℝ) * x^0 + ((1:ℝ)/4) * x^1
noncomputable def L0 (x : ℝ) : ℝ := (0:ℝ) * x^0
noncomputable def T0 (x : ℝ) : ℝ := x/4
theorem U0_bern (x : ℝ) : U0 x = (0:ℝ) * 1 * x^0 * (1-x)^1 + ((1:ℝ)/4) * 1 * x^1 * (1-x)^0 := by
  unfold U0
  ring
theorem cert0 (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((2*b+1)*U0 x+L0 x)^2 ≤ 4*b*U0 x*(gam*T0 x) := by
  have h := sub_nonneg.mpr hx1
  have he : 4*b*U0 x*(gam*T0 x)-((2*b+1)*U0 x+L0 x)^2 = (0:ℝ) * 1 * x^0 * (1-x)^0 := by
    unfold U0 L0 T0 gam b
    ring
  have hn : 0 ≤ (0:ℝ) * 1 * x^0 * (1-x)^0 := by positivity
  linarith only [he,hn]
theorem full0 (x q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    profile b (U0 x) (L0 x) q ≤ gam*T0 x := by
  have h := sub_nonneg.mpr hx1
  have hU : 0 < U0 x := by
    rw [U0_bern]
    positivity
  exact (prefix_iff b (U0 x) (L0 x) (gam*T0 x) (by unfold b; norm_num) hU).mpr (cert0 x hx.le hx1) q
noncomputable def U1 (x : ℝ) : ℝ := ((1:ℝ)/4) * x^0 + ((97:ℝ)/250) * x^1 + ((-274599143:ℝ)/3906250000) * x^2 + ((-46213486062211:ℝ)/1563750000000000) * x^3 + ((-973822091:ℝ)/1875000000000) * x^4
noncomputable def L1 (x : ℝ) : ℝ := (0:ℝ) * x^0 + (0:ℝ) * x^1 + ((78482022405255781:ℝ)/814453125000000000) * x^2 + ((12156802890865253993:ℝ)/390937500000000000000) * x^3 + ((212062420002433:ℝ)/468750000000000000) * x^4
noncomputable def T1 (x : ℝ) : ℝ := 1/4+97/250*x
theorem U1_bern (x : ℝ) : U1 x = ((1:ℝ)/4) * 1 * x^0 * (1-x)^4 + ((347:ℝ)/1000) * 4 * x^1 * (1-x)^3 + ((10131650857:ℝ)/23437500000) * 6 * x^2 * (1-x)^2 + ((3117886456086269:ℝ)/6255000000000000) * 4 * x^3 * (1-x)^1 + ((168143863477627:ℝ)/312750000000000) * 1 * x^4 * (1-x)^0 := by
  unfold U1
  ring
theorem cert1 (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((2*b+1)*U1 x+L1 x)^2 ≤ 4*b*U1 x*(gam*T1 x) := by
  have h := sub_nonneg.mpr hx1
  have he : 4*b*U1 x*(gam*T1 x)-((2*b+1)*U1 x+L1 x)^2 = (0:ℝ) * 1 * x^0 * (1-x)^8 + (0:ℝ) * 8 * x^1 * (1-x)^7 + ((352764488775023:ℝ)/364875000000000000000) * 28 * x^2 * (1-x)^6 + ((256507577573992885369:ℝ)/1094625000000000000000000) * 56 * x^3 * (1-x)^5 + ((50625235284715438445906030636330039:ℝ)/46433372497558593750000000000000000000) * 70 * x^4 * (1-x)^4 + ((975931810838470841345826269648827691:ℝ)/330192871093750000000000000000000000000) * 56 * x^5 * (1-x)^3 + ((943998090546772578975004285716555232733:ℝ)/158492578125000000000000000000000000000000) * 28 * x^6 * (1-x)^2 + ((43428897724279590671005026324934287739:ℝ)/4528359375000000000000000000000000000000) * 8 * x^7 * (1-x)^1 + ((8316619105607351711660548034329995911:ℝ)/679253906250000000000000000000000000000) * 1 * x^8 * (1-x)^0 := by
    unfold U1 L1 T1 gam b
    ring
  have hn : 0 ≤ (0:ℝ) * 1 * x^0 * (1-x)^8 + (0:ℝ) * 8 * x^1 * (1-x)^7 + ((352764488775023:ℝ)/364875000000000000000) * 28 * x^2 * (1-x)^6 + ((256507577573992885369:ℝ)/1094625000000000000000000) * 56 * x^3 * (1-x)^5 + ((50625235284715438445906030636330039:ℝ)/46433372497558593750000000000000000000) * 70 * x^4 * (1-x)^4 + ((975931810838470841345826269648827691:ℝ)/330192871093750000000000000000000000000) * 56 * x^5 * (1-x)^3 + ((943998090546772578975004285716555232733:ℝ)/158492578125000000000000000000000000000000) * 28 * x^6 * (1-x)^2 + ((43428897724279590671005026324934287739:ℝ)/4528359375000000000000000000000000000000) * 8 * x^7 * (1-x)^1 + ((8316619105607351711660548034329995911:ℝ)/679253906250000000000000000000000000000) * 1 * x^8 * (1-x)^0 := by positivity
  linarith only [he,hn]
theorem full1 (x q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    profile b (U1 x) (L1 x) q ≤ gam*T1 x := by
  have h := sub_nonneg.mpr hx1
  have hU : 0 < U1 x := by
    rw [U1_bern]
    positivity
  exact (prefix_iff b (U1 x) (L1 x) (gam*T1 x) (by unfold b; norm_num) hU).mpr (cert1 x hx.le hx1) q
noncomputable def U2 (x : ℝ) : ℝ := ((168143863477627:ℝ)/312750000000000) * x^0 + ((152382602190361:ℝ)/1042500000000000) * x^1 + ((-149390632773991:ℝ)/2085000000000000) * x^2 + ((-717498661:ℝ)/750000000000) * x^3
noncomputable def L2 (x : ℝ) : ℝ := ((10001006740734011599:ℝ)/78187500000000000000) * x^0 + ((23329011300198472519:ℝ)/86875000000000000000) * x^1 + ((36664306807262602133:ℝ)/521250000000000000000) * x^2 + ((156244660915343:ℝ)/187500000000000000) * x^3
noncomputable def T2 (x : ℝ) : ℝ := 319/500+181/500*x
theorem U2_bern (x : ℝ) : U2 x = ((168143863477627:ℝ)/312750000000000) * 1 * x^0 * (1-x)^3 + ((1833821236966631:ℝ)/3127500000000000) * 3 * x^1 * (1-x)^2 + ((3823017045539993:ℝ)/6255000000000000) * 3 * x^2 * (1-x)^1 + ((3823017045539993:ℝ)/6255000000000000) * 1 * x^3 * (1-x)^0 := by
  unfold U2
  ring
theorem cert2 (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((2*b+1)*U2 x+L2 x)^2 ≤ 4*b*U2 x*(gam*T2 x) := by
  have h := sub_nonneg.mpr hx1
  have he : 4*b*U2 x*(gam*T2 x)-((2*b+1)*U2 x+L2 x)^2 = ((8316619105607351711660548034329995911:ℝ)/679253906250000000000000000000000000000) * 1 * x^0 * (1-x)^6 + ((316759085518888545801934529584902629449:ℝ)/20377617187500000000000000000000000000000) * 6 * x^1 * (1-x)^5 + ((6633151285923342954034084633825126087087:ℝ)/339626953125000000000000000000000000000000) * 15 * x^2 * (1-x)^4 + ((31179334633144257047512552649950720259963:ℝ)/1358507812500000000000000000000000000000000) * 20 * x^3 * (1-x)^3 + ((95693584380971699173104958870510222485683:ℝ)/4075523437500000000000000000000000000000000) * 15 * x^4 * (1-x)^2 + ((1597776669110741156003781519002175135397:ℝ)/90567187500000000000000000000000000000000) * 6 * x^5 * (1-x)^1 + ((66375811414709703791077970350425135397:ℝ)/90567187500000000000000000000000000000000) * 1 * x^6 * (1-x)^0 := by
    unfold U2 L2 T2 gam b
    ring
  have hn : 0 ≤ ((8316619105607351711660548034329995911:ℝ)/679253906250000000000000000000000000000) * 1 * x^0 * (1-x)^6 + ((316759085518888545801934529584902629449:ℝ)/20377617187500000000000000000000000000000) * 6 * x^1 * (1-x)^5 + ((6633151285923342954034084633825126087087:ℝ)/339626953125000000000000000000000000000000) * 15 * x^2 * (1-x)^4 + ((31179334633144257047512552649950720259963:ℝ)/1358507812500000000000000000000000000000000) * 20 * x^3 * (1-x)^3 + ((95693584380971699173104958870510222485683:ℝ)/4075523437500000000000000000000000000000000) * 15 * x^4 * (1-x)^2 + ((1597776669110741156003781519002175135397:ℝ)/90567187500000000000000000000000000000000) * 6 * x^5 * (1-x)^1 + ((66375811414709703791077970350425135397:ℝ)/90567187500000000000000000000000000000000) * 1 * x^6 * (1-x)^0 := by positivity
  linarith only [he,hn]
theorem full2 (x q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    profile b (U2 x) (L2 x) q ≤ gam*T2 x := by
  have h := sub_nonneg.mpr hx1
  have hU : 0 < U2 x := by
    rw [U2_bern]
    positivity
  exact (prefix_iff b (U2 x) (L2 x) (gam*T2 x) (by unfold b; norm_num) hU).mpr (cert2 x hx.le hx1) q
theorem all_regions (x q : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    profile b (U0 x) (L0 x) q ≤ gam*T0 x ∧
    profile b (U1 x) (L1 x) q ≤ gam*T1 x ∧
    profile b (U2 x) (L2 x) q ≤ gam*T2 x := by
  by_cases h : x=0
  · subst x
    have hU1 : 0 < U1 0 := by norm_num [U1]
    have hU2 : 0 < U2 0 := by norm_num [U2]
    refine ⟨?_, ?_, ?_⟩
    · simp [profile,U0,L0,T0]
    · exact (prefix_iff b (U1 0) (L1 0) (gam*T1 0) (by unfold b; norm_num) hU1).mpr (cert1 0 (by norm_num) (by norm_num)) q
    · exact (prefix_iff b (U2 0) (L2 0) (gam*T2 0) (by unfold b; norm_num) hU2).mpr (cert2 0 (by norm_num) (by norm_num)) q
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    exact ⟨full0 x q hp hx1,full1 x q hp hx1,full2 x q hp hx1⟩
end KateDRSub


open MeasureTheory Set
open scoped Interval
namespace KateDRSub

noncomputable def poly4 (c0 c1 c2 c3 c4 a h t : ℝ) : ℝ :=
  c0+c1*((t-a)/h)+c2*((t-a)/h)^2+c3*((t-a)/h)^3+c4*((t-a)/h)^4

noncomputable def dpoly4 (c1 c2 c3 c4 a h t : ℝ) : ℝ :=
  (c1+2*c2*((t-a)/h)+3*c3*((t-a)/h)^2+4*c4*((t-a)/h)^3)/h

theorem deriv_poly4 (c0 c1 c2 c3 c4 a h t : ℝ) (hh : h ≠ 0) :
    HasDerivAt (poly4 c0 c1 c2 c3 c4 a h) (dpoly4 c1 c2 c3 c4 a h t) t := by
  have hx : HasDerivAt (fun t : ℝ => (t-a)/h) (1/h) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const h
  have H := ((((hasDerivAt_const t c0).add (hx.const_mul c1)).add
    ((hx.pow 2).const_mul c2)).add ((hx.pow 3).const_mul c3)).add ((hx.pow 4).const_mul c4)
  have H' : HasDerivAt (poly4 c0 c1 c2 c3 c4 a h)
      (0+c1*(1/h)+c2*(2*((t-a)/h)^1*(1/h))+c3*(3*((t-a)/h)^2*(1/h))+c4*(4*((t-a)/h)^3*(1/h))) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub] using! H
  have he : 0+c1*(1/h)+c2*(2*((t-a)/h)^1*(1/h))+c3*(3*((t-a)/h)^2*(1/h))+c4*(4*((t-a)/h)^3*(1/h)) = dpoly4 c1 c2 c3 c4 a h t := by
    unfold dpoly4
    ring
  rw [he] at H'
  exact H'

theorem pieceIntegral {f g F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : Continuous g) (hF : Continuous F)
    (hderiv : ∀ t, HasDerivAt F (g t) t)
    (he : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = F b - F a := by
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hfg : EqOn g f (uIoo a b) := by
    rw [uIoo_of_le hab]
    intro t ht
    exact (he t ht).symm
  refine ⟨hi.congr_uIoo hfg, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab he]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF.continuousOn (fun t _ => hderiv t) hi

end KateDRSub


open MeasureTheory Set
open scoped Interval
namespace KateDRSub
open DRSub4633
set_option maxHeartbeats 3000000
noncomputable def up0 : ℝ → ℝ := poly4 (0) (1/4) (0) (0) (0) (0) (1/4)
noncomputable def lp0 : ℝ → ℝ := poly4 (0) (0) (0) (0) (0) (0) (1/4)
noncomputable def wp0 : ℝ → ℝ := poly4 ((1*(1/4))/(1/4)) ((2*(0))/(1/4)) ((3*(0))/(1/4)) ((4*(0))/(1/4)) (0) (0) (1/4)
noncomputable def dw0 : ℝ → ℝ := dpoly4 ((2*(0))/(1/4)) ((3*(0))/(1/4)) ((4*(0))/(1/4)) (0) (0) (1/4)
noncomputable def dl0 : ℝ → ℝ := dpoly4 (0) (0) (0) (0) (0) (1/4)
theorem density0 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/4:ℝ)) :
    wDens t + varpiDens t = -dw0 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold wDens varpiDens t0 t1 bPar dw0 dpoly4
  rw [if_pos (by linarith : t < 1/4),if_neg (by push_neg; intro h; linarith : ¬ (1/4 ≤ t ∧ t ≤ 319/500))]
  ring
theorem densInt0 (a b' : ℝ) (ha : (0:ℝ) ≤ a) (hb : b' ≤ (1/4:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (fun t => wDens t + varpiDens t) volume a b' ∧
      (∫ t in a..b', (wDens t+varpiDens t)) = wp0 a - wp0 b' := by
  have hh : ∀ t, HasDerivAt (fun x => -wp0 x) (-dw0 t) t := by
    intro t
    exact (deriv_poly4 ((1*(1/4))/(1/4)) ((2*(0))/(1/4)) ((3*(0))/(1/4)) ((4*(0))/(1/4)) (0) (0) (1/4) t (by norm_num)).neg
  have h := pieceIntegral (f := fun t => wDens t + varpiDens t)
    (g := fun t => -dw0 t) (F := fun t => -wp0 t) hab
    (by unfold dw0 dpoly4; fun_prop) (by unfold wp0 poly4; fun_prop) hh
    (fun t ht => density0 t ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩)
  exact ⟨h.1,by rw [h.2]; ring⟩
noncomputable def up1 : ℝ → ℝ := poly4 (1/4) (97/250) (-274599143/3906250000) (-46213486062211/1563750000000000) (-973822091/1875000000000) (1/4) (97/250)
noncomputable def lp1 : ℝ → ℝ := poly4 (0) (0) (78482022405255781/814453125000000000) (12156802890865253993/390937500000000000000) (212062420002433/468750000000000000) (1/4) (97/250)
noncomputable def wp1 : ℝ → ℝ := poly4 ((1*(97/250))/(97/250)) ((2*(-274599143/3906250000))/(97/250)) ((3*(-46213486062211/1563750000000000))/(97/250)) ((4*(-973822091/1875000000000))/(97/250)) (0) (1/4) (97/250)
noncomputable def dw1 : ℝ → ℝ := dpoly4 ((2*(-274599143/3906250000))/(97/250)) ((3*(-46213486062211/1563750000000000))/(97/250)) ((4*(-973822091/1875000000000))/(97/250)) (0) (1/4) (97/250)
noncomputable def dl1 : ℝ → ℝ := dpoly4 (0) (78482022405255781/814453125000000000) (12156802890865253993/390937500000000000000) (212062420002433/468750000000000000) (1/4) (97/250)
theorem density1 (t : ℝ) (ht : t ∈ Ioo (1/4:ℝ) (319/500:ℝ)) :
    wDens t + varpiDens t = -dw1 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold wDens varpiDens t0 t1 bPar dw1 dpoly4
  rw [if_neg (by linarith : ¬ t < 1/4),if_pos (by linarith : t ≤ 319/500),if_pos (by constructor <;> linarith : 1/4 ≤ t ∧ t ≤ 319/500)]
  ring
theorem densInt1 (a b' : ℝ) (ha : (1/4:ℝ) ≤ a) (hb : b' ≤ (319/500:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (fun t => wDens t + varpiDens t) volume a b' ∧
      (∫ t in a..b', (wDens t+varpiDens t)) = wp1 a - wp1 b' := by
  have hh : ∀ t, HasDerivAt (fun x => -wp1 x) (-dw1 t) t := by
    intro t
    exact (deriv_poly4 ((1*(97/250))/(97/250)) ((2*(-274599143/3906250000))/(97/250)) ((3*(-46213486062211/1563750000000000))/(97/250)) ((4*(-973822091/1875000000000))/(97/250)) (0) (1/4) (97/250) t (by norm_num)).neg
  have h := pieceIntegral (f := fun t => wDens t + varpiDens t)
    (g := fun t => -dw1 t) (F := fun t => -wp1 t) hab
    (by unfold dw1 dpoly4; fun_prop) (by unfold wp1 poly4; fun_prop) hh
    (fun t ht => density1 t ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩)
  exact ⟨h.1,by rw [h.2]; ring⟩
noncomputable def up2 : ℝ → ℝ := poly4 (168143863477627/312750000000000) (152382602190361/1042500000000000) (-149390632773991/2085000000000000) (-717498661/750000000000) (0) (319/500) (181/500)
noncomputable def lp2 : ℝ → ℝ := poly4 (10001006740734011599/78187500000000000000) (23329011300198472519/86875000000000000000) (36664306807262602133/521250000000000000000) (156244660915343/187500000000000000) (0) (319/500) (181/500)
noncomputable def wp2 : ℝ → ℝ := poly4 ((1*(152382602190361/1042500000000000))/(181/500)) ((2*(-149390632773991/2085000000000000))/(181/500)) ((3*(-717498661/750000000000))/(181/500)) ((4*(0))/(181/500)) (0) (319/500) (181/500)
noncomputable def dw2 : ℝ → ℝ := dpoly4 ((2*(-149390632773991/2085000000000000))/(181/500)) ((3*(-717498661/750000000000))/(181/500)) ((4*(0))/(181/500)) (0) (319/500) (181/500)
noncomputable def dl2 : ℝ → ℝ := dpoly4 (23329011300198472519/86875000000000000000) (36664306807262602133/521250000000000000000) (156244660915343/187500000000000000) (0) (319/500) (181/500)
theorem density2 (t : ℝ) (ht : t ∈ Ioo (319/500:ℝ) (1:ℝ)) :
    wDens t + varpiDens t = -dw2 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold wDens varpiDens t0 t1 bPar dw2 dpoly4
  rw [if_neg (by linarith : ¬ t < 1/4),if_neg (by linarith : ¬ t ≤ 319/500),if_neg (by push_neg; intro h; linarith : ¬ (1/4 ≤ t ∧ t ≤ 319/500))]
  ring
theorem densInt2 (a b' : ℝ) (ha : (319/500:ℝ) ≤ a) (hb : b' ≤ (1:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (fun t => wDens t + varpiDens t) volume a b' ∧
      (∫ t in a..b', (wDens t+varpiDens t)) = wp2 a - wp2 b' := by
  have hh : ∀ t, HasDerivAt (fun x => -wp2 x) (-dw2 t) t := by
    intro t
    exact (deriv_poly4 ((1*(152382602190361/1042500000000000))/(181/500)) ((2*(-149390632773991/2085000000000000))/(181/500)) ((3*(-717498661/750000000000))/(181/500)) ((4*(0))/(181/500)) (0) (319/500) (181/500) t (by norm_num)).neg
  have h := pieceIntegral (f := fun t => wDens t + varpiDens t)
    (g := fun t => -dw2 t) (F := fun t => -wp2 t) hab
    (by unfold dw2 dpoly4; fun_prop) (by unfold wp2 poly4; fun_prop) hh
    (fun t ht => density2 t ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩)
  exact ⟨h.1,by rw [h.2]; ring⟩
theorem tail2 (t : ℝ) (ht : t ∈ Icc (319/500:ℝ) 1) : WTail t = wp2 t := by
  rw [WTail,(densInt2 t 1 ht.1 le_rfl ht.2).2]
  have he : wp2 1=0 := by norm_num [wp2,poly4]
  rw [he,sub_zero]
theorem tail1 (t : ℝ) (ht : t ∈ Icc (1/4:ℝ) (319/500)) : WTail t = wp1 t := by
  have h1 := densInt1 t (319/500) ht.1 le_rfl ht.2
  have h2 := densInt2 (319/500) 1 le_rfl le_rfl (by norm_num)
  unfold WTail
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,h1.2,h2.2]
  have he : wp1 (319/500) = wp2 (319/500) := by norm_num [wp1,wp2,poly4]
  have hz : wp2 1 = 0 := by norm_num [wp2,poly4]
  linarith
theorem tail0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) : WTail t = wp0 t := by
  have h0 := densInt0 t (1/4) ht.1 le_rfl ht.2
  have h1 := densInt1 (1/4) (319/500) le_rfl le_rfl (by norm_num)
  have h2 := densInt2 (319/500) 1 le_rfl le_rfl (by norm_num)
  unfold WTail
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0.1.trans h1.1) h2.1,
      ← intervalIntegral.integral_add_adjacent_intervals h0.1 h1.1,h0.2,h1.2,h2.2]
  have he0 : wp0 (1/4)=wp1 (1/4) := by norm_num [wp0,wp1,poly4]
  have he1 : wp1 (319/500)=wp2 (319/500) := by norm_num [wp1,wp2,poly4]
  have hz : wp2 1=0 := by norm_num [wp2,poly4]
  linarith
end KateDRSub


open MeasureTheory Set
open scoped Interval
namespace KateDRSub
open DRSub4633
set_option maxHeartbeats 4000000
theorem lam_eq0 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/4:ℝ)) :
    lam t = dl0 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold lam kappa
  rw [tail0 t ⟨ht.1.le,ht.2.le⟩]
  unfold wDens kappa0 t0 t1 bPar wp0 poly4 dl0 dpoly4
  rw [if_pos (by linarith : t < 1/4),if_pos (by constructor <;> linarith : 0 ≤ t ∧ t < 1/4)]
  ring
noncomputable def gp0 (q t : ℝ) : ℝ := LamFun q * up0 t + cFun q * lp0 t - Gam*t
noncomputable def dp0 (q t : ℝ) : ℝ := LamFun q * wp0 t + cFun q * dl0 t - Gam
theorem gp_deriv0 (q t : ℝ) : HasDerivAt (gp0 q) (dp0 q t) t := by
  have hu : HasDerivAt up0 (wp0 t) t := by
    have h := deriv_poly4 (0) (1/4) (0) (0) (0) (0) (1/4) t (by norm_num)
    have he : dpoly4 (1/4) (0) (0) (0) (0) (1/4) t = wp0 t := by
      unfold dpoly4 wp0 poly4
      ring
    rw [he] at h
    exact h
  have hl : HasDerivAt lp0 (dl0 t) t :=
    deriv_poly4 (0) (0) (0) (0) (0) (0) (1/4) t (by norm_num)
  have h := ((hu.const_mul (LamFun q)).add (hl.const_mul (cFun q))).sub ((hasDerivAt_id t).const_mul Gam)
  simpa [gp0,dp0] using! h
theorem fInt0 (q a b' : ℝ) (ha : (0:ℝ) ≤ a) (hb : b' ≤ (1/4:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (FqInt q) volume a b' ∧
      (∫ t in a..b', FqInt q t) = gp0 q b' - gp0 q a := by
  apply pieceIntegral hab
    (by unfold dp0 wp0 poly4 dl0 dpoly4; fun_prop)
    (by unfold gp0 up0 lp0 poly4; fun_prop)
    (gp_deriv0 q)
  intro t ht
  have h : t ∈ Ioo (0:ℝ) (1/4:ℝ) := ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩
  unfold FqInt dp0
  rw [tail0 t ⟨h.1.le,h.2.le⟩,lam_eq0 t h]
theorem gp_eq0 (q t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4:ℝ)) : gp0 q t ≤ 0 := by
  let x : ℝ := (t-(0))/(1/4)
  have hx : 0 ≤ x := by dsimp [x]; apply div_nonneg <;> linarith [ht.1]
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num : (0:ℝ) < (1/4))).2; linarith [ht.2]
  have hh := (all_regions x q hx hx1).1
  have hu : up0 t = U0 x := by unfold up0 poly4 U0 x; ring
  have hl : lp0 t = L0 x := by unfold lp0 poly4 L0 x; ring
  have hT : T0 x = t := by unfold T0 x; ring
  have hc : LamFun q = cFun q * (bPar+1-q) := by unfold LamFun varthetaFun cFun bPar; ring
  unfold gp0
  rw [hu,hl,hc]
  unfold cFun bPar Gam
  unfold profile b gam at hh
  rw [hT] at hh
  simp only [b,bPar] at hh ⊢
  nlinarith only [hh]
theorem lam_eq1 (t : ℝ) (ht : t ∈ Ioo (1/4:ℝ) (319/500:ℝ)) :
    lam t = dl1 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold lam kappa
  rw [tail1 t ⟨ht.1.le,ht.2.le⟩]
  unfold wDens kappa0 t0 t1 bPar wp1 poly4 dl1 dpoly4
  rw [if_neg (by linarith : ¬ t < 1/4),if_pos (by linarith : t ≤ 319/500),if_neg (by intro h; linarith [h.2] : ¬ (0 ≤ t ∧ t < 1/4))]
  ring
noncomputable def gp1 (q t : ℝ) : ℝ := LamFun q * up1 t + cFun q * lp1 t - Gam*t
noncomputable def dp1 (q t : ℝ) : ℝ := LamFun q * wp1 t + cFun q * dl1 t - Gam
theorem gp_deriv1 (q t : ℝ) : HasDerivAt (gp1 q) (dp1 q t) t := by
  have hu : HasDerivAt up1 (wp1 t) t := by
    have h := deriv_poly4 (1/4) (97/250) (-274599143/3906250000) (-46213486062211/1563750000000000) (-973822091/1875000000000) (1/4) (97/250) t (by norm_num)
    have he : dpoly4 (97/250) (-274599143/3906250000) (-46213486062211/1563750000000000) (-973822091/1875000000000) (1/4) (97/250) t = wp1 t := by
      unfold dpoly4 wp1 poly4
      ring
    rw [he] at h
    exact h
  have hl : HasDerivAt lp1 (dl1 t) t :=
    deriv_poly4 (0) (0) (78482022405255781/814453125000000000) (12156802890865253993/390937500000000000000) (212062420002433/468750000000000000) (1/4) (97/250) t (by norm_num)
  have h := ((hu.const_mul (LamFun q)).add (hl.const_mul (cFun q))).sub ((hasDerivAt_id t).const_mul Gam)
  simpa [gp1,dp1] using! h
theorem fInt1 (q a b' : ℝ) (ha : (1/4:ℝ) ≤ a) (hb : b' ≤ (319/500:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (FqInt q) volume a b' ∧
      (∫ t in a..b', FqInt q t) = gp1 q b' - gp1 q a := by
  apply pieceIntegral hab
    (by unfold dp1 wp1 poly4 dl1 dpoly4; fun_prop)
    (by unfold gp1 up1 lp1 poly4; fun_prop)
    (gp_deriv1 q)
  intro t ht
  have h : t ∈ Ioo (1/4:ℝ) (319/500:ℝ) := ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩
  unfold FqInt dp1
  rw [tail1 t ⟨h.1.le,h.2.le⟩,lam_eq1 t h]
theorem gp_eq1 (q t : ℝ) (ht : t ∈ Icc (1/4:ℝ) (319/500:ℝ)) : gp1 q t ≤ 0 := by
  let x : ℝ := (t-(1/4))/(97/250)
  have hx : 0 ≤ x := by dsimp [x]; apply div_nonneg <;> linarith [ht.1]
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num : (0:ℝ) < (97/250))).2; linarith [ht.2]
  have hh := (all_regions x q hx hx1).2.1
  have hu : up1 t = U1 x := by unfold up1 poly4 U1 x; ring
  have hl : lp1 t = L1 x := by unfold lp1 poly4 L1 x; ring
  have hT : T1 x = t := by unfold T1 x; ring
  have hc : LamFun q = cFun q * (bPar+1-q) := by unfold LamFun varthetaFun cFun bPar; ring
  unfold gp1
  rw [hu,hl,hc]
  unfold cFun bPar Gam
  unfold profile b gam at hh
  rw [hT] at hh
  simp only [b,bPar] at hh ⊢
  nlinarith only [hh]
theorem lam_eq2 (t : ℝ) (ht : t ∈ Ioo (319/500:ℝ) (1:ℝ)) :
    lam t = dl2 t := by
  have h0 := ht.1
  have h1 := ht.2
  unfold lam kappa
  rw [tail2 t ⟨ht.1.le,ht.2.le⟩]
  unfold wDens kappa0 t0 t1 bPar wp2 poly4 dl2 dpoly4
  rw [if_neg (by linarith : ¬ t < 1/4),if_neg (by linarith : ¬ t ≤ 319/500),if_neg (by intro h; linarith [h.2] : ¬ (0 ≤ t ∧ t < 1/4))]
  ring
noncomputable def gp2 (q t : ℝ) : ℝ := LamFun q * up2 t + cFun q * lp2 t - Gam*t
noncomputable def dp2 (q t : ℝ) : ℝ := LamFun q * wp2 t + cFun q * dl2 t - Gam
theorem gp_deriv2 (q t : ℝ) : HasDerivAt (gp2 q) (dp2 q t) t := by
  have hu : HasDerivAt up2 (wp2 t) t := by
    have h := deriv_poly4 (168143863477627/312750000000000) (152382602190361/1042500000000000) (-149390632773991/2085000000000000) (-717498661/750000000000) (0) (319/500) (181/500) t (by norm_num)
    have he : dpoly4 (152382602190361/1042500000000000) (-149390632773991/2085000000000000) (-717498661/750000000000) (0) (319/500) (181/500) t = wp2 t := by
      unfold dpoly4 wp2 poly4
      ring
    rw [he] at h
    exact h
  have hl : HasDerivAt lp2 (dl2 t) t :=
    deriv_poly4 (10001006740734011599/78187500000000000000) (23329011300198472519/86875000000000000000) (36664306807262602133/521250000000000000000) (156244660915343/187500000000000000) (0) (319/500) (181/500) t (by norm_num)
  have h := ((hu.const_mul (LamFun q)).add (hl.const_mul (cFun q))).sub ((hasDerivAt_id t).const_mul Gam)
  simpa [gp2,dp2] using! h
theorem fInt2 (q a b' : ℝ) (ha : (319/500:ℝ) ≤ a) (hb : b' ≤ (1:ℝ)) (hab : a ≤ b') :
    IntervalIntegrable (FqInt q) volume a b' ∧
      (∫ t in a..b', FqInt q t) = gp2 q b' - gp2 q a := by
  apply pieceIntegral hab
    (by unfold dp2 wp2 poly4 dl2 dpoly4; fun_prop)
    (by unfold gp2 up2 lp2 poly4; fun_prop)
    (gp_deriv2 q)
  intro t ht
  have h : t ∈ Ioo (319/500:ℝ) (1:ℝ) := ⟨lt_of_le_of_lt ha ht.1,lt_of_lt_of_le ht.2 hb⟩
  unfold FqInt dp2
  rw [tail2 t ⟨h.1.le,h.2.le⟩,lam_eq2 t h]
theorem gp_eq2 (q t : ℝ) (ht : t ∈ Icc (319/500:ℝ) (1:ℝ)) : gp2 q t ≤ 0 := by
  let x : ℝ := (t-(319/500))/(181/500)
  have hx : 0 ≤ x := by dsimp [x]; apply div_nonneg <;> linarith [ht.1]
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num : (0:ℝ) < (181/500))).2; linarith [ht.2]
  have hh := (all_regions x q hx hx1).2.2
  have hu : up2 t = U2 x := by unfold up2 poly4 U2 x; ring
  have hl : lp2 t = L2 x := by unfold lp2 poly4 L2 x; ring
  have hT : T2 x = t := by unfold T2 x; ring
  have hc : LamFun q = cFun q * (bPar+1-q) := by unfold LamFun varthetaFun cFun bPar; ring
  unfold gp2
  rw [hu,hl,hc]
  unfold cFun bPar Gam
  unfold profile b gam at hh
  rw [hT] at hh
  simp only [b,bPar] at hh ⊢
  nlinarith only [hh]
theorem prefix_bound (T : ℝ) (hT : T ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) : PqPrefix q T ≤ 0 := by
  have hzero : gp0 q 0 = 0 := by norm_num [gp0,up0,lp0,poly4]
  have h01 : gp0 q (1/4) = gp1 q (1/4) := by norm_num [gp0,gp1,up0,lp0,up1,lp1,poly4]
  have h12 : gp1 q (319/500) = gp2 q (319/500) := by norm_num [gp1,gp2,up1,lp1,up2,lp2,poly4]
  unfold PqPrefix
  by_cases h0 : T ≤ 1/4
  · rw [(fInt0 q 0 T le_rfl h0 hT.1).2,hzero,sub_zero]
    exact gp_eq0 q T ⟨hT.1,h0⟩
  · have ha : 1/4 ≤ T := le_of_not_ge h0
    have hI0 := fInt0 q 0 (1/4) le_rfl le_rfl (by norm_num)
    by_cases h1 : T ≤ 319/500
    · have hI1 := fInt1 q (1/4) T le_rfl h1 ha
      rw [← intervalIntegral.integral_add_adjacent_intervals hI0.1 hI1.1,hI0.2,hI1.2,hzero,h01]
      linarith only [gp_eq1 q T ⟨ha,h1⟩]
    · have hb : 319/500 ≤ T := le_of_not_ge h1
      have hI1 := fInt1 q (1/4) (319/500) le_rfl le_rfl (by norm_num)
      have hI2 := fInt2 q (319/500) T le_rfl hT.2 hb
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI0.1.trans hI1.1) hI2.1,
        ← intervalIntegral.integral_add_adjacent_intervals hI0.1 hI1.1,hI0.2,hI1.2,hI2.2,hzero,h01,h12]
      linarith only [gp_eq2 q T ⟨hb,hT.2⟩]
end KateDRSub

open DRSub4633
theorem solution (T : ℝ) (hT : T ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) : PqPrefix q T ≤ 0 := KateDRSub.prefix_bound T hT q
