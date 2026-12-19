-- Prove2me | solution 1 for PriorAgnosticAgg.kong_core_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:17:37.092409+00:00
-- url     : https://prove2.me/submissions/733882a5-a977-43ca-b807-1c8018ce3fe5

import Mathlib

namespace PriorAgnosticAgg

namespace KongC
open Set


/-- the Padé-type bound `log x ≤ (x-1)(x+5)/(2(2x+1))`, valid for every `x > 0`. -/
noncomputable def pade (x : ℝ) : ℝ := (x - 1) * (x + 5) / (2 * (2 * x + 1))

lemma hasDerivAt_padeGap {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => pade y - Real.log y) (4 * (x - 1) ^ 3 / (x * (4 * x + 2) ^ 2)) x := by
  have h1 : (2 * (2 * x + 1)) ≠ 0 := by positivity
  have hp : HasDerivAt (fun y => pade y) (((1 * (x + 5) + (x - 1) * 1) * (2 * (2 * x + 1))
      - (x - 1) * (x + 5) * (2 * (2 * 1))) / (2 * (2 * x + 1)) ^ 2) x := by
    unfold pade
    exact (((hasDerivAt_id' x).sub_const 1).mul ((hasDerivAt_id' x).add_const 5)).div
      ((((hasDerivAt_id' x).const_mul 2).add_const 1).const_mul 2) h1
  refine (hp.sub (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
  field_simp
  ring

lemma log_le_pade {x : ℝ} (hx : 0 < x) : Real.log x ≤ pade x := by
  set f := fun y => pade y - Real.log y with hf
  have f1 : f 1 = 0 := by simp [hf, pade]
  have cont : ContinuousOn f (Ioi 0) := fun y hy =>
    (hasDerivAt_padeGap (mem_Ioi.1 hy)).continuousAt.continuousWithinAt
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  rcases le_total 1 x with h | h
  · have mono : MonotoneOn f (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (cont.mono fun y hy => ?_) ?_ ?_
      · exact lt_of_lt_of_le one_pos (mem_Ici.1 hy)
      · intro y hy
        rw [interior_Ici] at hy
        exact (hasDerivAt_padeGap (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy0 : 0 < y := lt_trans one_pos hy
        rw [(hasDerivAt_padeGap hy0).deriv]
        have : 0 ≤ (y - 1) ^ 3 := pow_nonneg (by linarith [mem_Ioi.1 hy]) 3
        positivity
    have := mono (mem_Ici.2 le_rfl) h h
    rw [f1] at this; exact this
  · have anti : AntitoneOn f (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (cont.mono fun y hy => hy.1) ?_ ?_
      · intro y hy
        rw [interior_Ioc] at hy
        exact (hasDerivAt_padeGap hy.1).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        rw [(hasDerivAt_padeGap hy.1).deriv]
        have : (y - 1) ^ 3 ≤ 0 := by
          have : y - 1 ≤ 0 := by linarith [hy.2]
          nlinarith [sq_nonneg (y - 1)]
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by have := hy.1; positivity)
    have := anti ⟨hx, h⟩ ⟨one_pos, le_refl 1⟩ h
    rw [f1] at this; exact this

/-- `σ(ℓ)²` with `σ` the logistic function -/
noncomputable def Gl (l : ℝ) : ℝ := (Real.exp l / (1 + Real.exp l)) ^ 2
/-- the convexifying term `½ log(1 + e^ℓ/6)` -/
noncomputable def ph (l : ℝ) : ℝ := 1 / 2 * Real.log (1 + Real.exp l / 6)
noncomputable def Hl (l : ℝ) : ℝ := Gl l + ph l
noncomputable def kH (E : ℝ) : ℝ := 2 * E ^ 2 / (1 + E) ^ 3 + E / (2 * (E + 6))

lemma hasDerivAt_Hl (l : ℝ) : HasDerivAt Hl (kH (Real.exp l)) l := by
  have e := Real.hasDerivAt_exp l
  have h1 : (1 + Real.exp l) ≠ 0 := by positivity
  have h6 : (1 + Real.exp l / 6) ≠ 0 := by positivity
  have H := ((e.div (e.const_add 1) h1).pow 2).add ((((e.div_const 6).const_add 1).log h6).const_mul (1 / 2))
  unfold Hl Gl ph
  refine H.congr_deriv ?_
  unfold kH
  have : 0 < Real.exp l := Real.exp_pos l
  norm_num
  field_simp
  ring

lemma hasDerivAt_kH {E : ℝ} (hE : 0 < E) :
    HasDerivAt kH (2 * E * (2 - E) / (1 + E) ^ 4 + 3 / (E + 6) ^ 2) E := by
  have h1 : (1 + E) ^ 3 ≠ 0 := by positivity
  have h2 : (2 * (E + 6)) ≠ 0 := by positivity
  have a := (((hasDerivAt_id' E).pow 2).const_mul 2).div (((hasDerivAt_id' E).const_add 1).pow 3) h1
  have b := (hasDerivAt_id' E).div (((hasDerivAt_id' E).add_const 6).const_mul 2) h2
  unfold kH
  refine (a.add b).congr_deriv ?_
  norm_num
  field_simp
  ring

lemma kH_mono : MonotoneOn kH (Ici 0) := by
  have cont : ContinuousOn kH (Ici 0) := by
    unfold kH
    refine ContinuousOn.add ?_ ?_
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
        have : (0:ℝ) ≤ x := hx; positivity
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
        have : (0:ℝ) ≤ x := hx; positivity
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) cont ?_ ?_
  · intro y hy; rw [interior_Ici] at hy
    exact (hasDerivAt_kH hy).differentiableAt.differentiableWithinAt
  · intro y hy; rw [interior_Ici] at hy
    have hy0 : 0 < y := hy
    rw [(hasDerivAt_kH hy0).deriv]
    have key : 0 ≤ y ^ 4 - 8 * y ^ 3 - 6 * y ^ 2 + 156 * y + 3 := by
      nlinarith [sq_nonneg (y ^ 2 - 4 * y - 11), sq_nonneg (y - 2), mul_pos hy0 hy0,
        sq_nonneg (y ^ 2 - 4 * y), sq_nonneg (y - 1)]
    have e : 2 * y * (2 - y) / (1 + y) ^ 4 + 3 / (y + 6) ^ 2
        = (y ^ 4 - 8 * y ^ 3 - 6 * y ^ 2 + 156 * y + 3) / ((1 + y) ^ 4 * (y + 6) ^ 2) := by
      field_simp; ring
    rw [e]; positivity

lemma convex_Hl : ConvexOn ℝ univ Hl := by
  have hd : Differentiable ℝ Hl := fun l => (hasDerivAt_Hl l).differentiableAt
  have hderiv : deriv Hl = fun l => kH (Real.exp l) := funext fun l => (hasDerivAt_Hl l).deriv
  refine Monotone.convexOn_univ_of_deriv hd ?_
  rw [hderiv]
  intro a b hab
  exact kH_mono (Real.exp_pos a).le (Real.exp_pos b).le (Real.exp_le_exp.2 hab)

/-- tangent inequality for `ph` -/
lemma ph_tangent (x y : ℝ) :
    ph y + 1 / 2 * (Real.exp y / (6 + Real.exp y)) * (x - y) ≤ ph x := by
  unfold ph
  set X := Real.exp x; set Y := Real.exp y
  have hX : 0 < X := Real.exp_pos x
  have hY : 0 < Y := Real.exp_pos y
  have w1 : 0 ≤ 6 / (6 + Y) := by positivity
  have w2 : 0 ≤ Y / (6 + Y) := by positivity
  have ws : 6 / (6 + Y) + Y / (6 + Y) = 1 := by field_simp
  have am := Real.geom_mean_le_arith_mean2_weighted w1 w2 zero_le_one (le_of_lt (div_pos hX hY)) ws
  rw [Real.one_rpow, one_mul] at am
  have hpos : 0 < (X / Y) ^ (Y / (6 + Y)) := Real.rpow_pos_of_pos (div_pos hX hY) _
  have hl := Real.log_le_log hpos am
  rw [Real.log_rpow (div_pos hX hY), Real.log_div hX.ne' hY.ne', Real.log_exp, Real.log_exp] at hl
  have e : 6 / (6 + Y) * 1 + Y / (6 + Y) * (X / Y) = (1 + X / 6) / (1 + Y / 6) := by
    field_simp
  rw [e, Real.log_div (by positivity) (by positivity)] at hl
  nlinarith

/-- the certificate numerator in the coordinates `t = PS`, `d = (P - S)²` -/
noncomputable def NA (t d : ℝ) : ℝ := ((1:ℝ)/3) * t ^ 9 * d ^ 0 + ((1:ℝ)/6) * t ^ 8 * d ^ 1 + ((-7:ℝ)/9) * t ^ 8 * d ^ 0 + ((-2:ℝ)/9) * t ^ 7 * d ^ 1 + ((-1:ℝ)/9) * t ^ 7 * d ^ 0 + ((-1:ℝ)/18) * t ^ 6 * d ^ 2 + ((23:ℝ)/18) * t ^ 6 * d ^ 1 + ((26:ℝ)/9) * t ^ 6 * d ^ 0 + (1:ℝ) * t ^ 5 * d ^ 2 + ((-76:ℝ)/9) * t ^ 5 * d ^ 1 + ((-61:ℝ)/9) * t ^ 5 * d ^ 0 + ((1:ℝ)/6) * t ^ 4 * d ^ 3 + ((-19:ℝ)/9) * t ^ 4 * d ^ 2 + ((-13:ℝ)/18) * t ^ 4 * d ^ 1 + ((29:ℝ)/3) * t ^ 4 * d ^ 0 + (2:ℝ) * t ^ 3 * d ^ 2 + ((142:ℝ)/9) * t ^ 3 * d ^ 1 + ((-83:ℝ)/9) * t ^ 3 * d ^ 0 + ((1:ℝ)/3) * t ^ 2 * d ^ 3 + ((71:ℝ)/18) * t ^ 2 * d ^ 2 + ((-59:ℝ)/18) * t ^ 2 * d ^ 1 + ((56:ℝ)/9) * t ^ 2 * d ^ 0 + (1:ℝ) * t ^ 1 * d ^ 2 + (8:ℝ) * t ^ 1 * d ^ 1 + ((-26:ℝ)/9) * t ^ 1 * d ^ 0 + ((1:ℝ)/6) * t ^ 0 * d ^ 3 + (2:ℝ) * t ^ 0 * d ^ 2 + ((-13:ℝ)/9) * t ^ 0 * d ^ 1 + ((2:ℝ)/3) * t ^ 0 * d ^ 0

lemma sosA (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) : 0 ≤ NA t d := by
  have e : NA t d =
      ((2:ℝ)/3) * ((1:ℝ) * ((t - 1)^2) + ((-651:ℝ)/1000) * (t*(t - 1)^2) + ((723:ℝ)/2000) * (t^2*(t - 1)^2) + ((-2751:ℝ)/2000) * (d) + ((291:ℝ)/1000) * (d*t) + ((-39:ℝ)/1000) * (d*t^2) + ((-99:ℝ)/2000) * (d*t^3)) ^ 2 +
      ((1348199:ℝ)/1500000) * ((1:ℝ) * (t*(t - 1)^2) + ((-822327:ℝ)/2696398) * (t^2*(t - 1)^2) + ((-137901:ℝ)/2696398) * (d) + ((-568059:ℝ)/1348199) * (d*t) + ((-268389:ℝ)/1348199) * (d*t^2) + ((244551:ℝ)/2696398) * (d*t^3)) ^ 2 +
      ((9304656547:ℝ)/12133791000) * ((1:ℝ) * (t^2*(t - 1)^2) + ((-4787061651:ℝ)/9304656547) * (d) + ((-12804204357:ℝ)/18609313094) * (d*t) + ((-3751385886:ℝ)/9304656547) * (d*t^2) + ((-1482871374:ℝ)/9304656547) * (d*t^3)) ^ 2 +
      ((3076776657161:ℝ)/4652328273500) * ((1:ℝ) * (d) + ((-567463606849:ℝ)/3076776657161) * (d*t) + ((-1107019886885:ℝ)/6153553314322) * (d*t^2) + ((17705253307:ℝ)/6153553314322) * (d*t^3)) ^ 2 +
      ((134566345512387011:ℝ)/110763959657796000) * ((1:ℝ) * (d*t) + ((-40704802168409712:ℝ)/134566345512387011) * (d*t^2) + ((-14929454920540086:ℝ)/134566345512387011) * (d*t^3)) ^ 2 +
      ((690426655044297257651:ℝ)/2422194219222966198000) * ((1:ℝ) * (d*t^2) + ((-353059057921793636367:ℝ)/690426655044297257651) * (d*t^3)) ^ 2 +
      ((7598200837325279011561:ℝ)/3106919947699337659429500) * ((1:ℝ) * (d*t^3)) ^ 2 +
      t * ((1453:ℝ)/2250) * ((1:ℝ) * ((t - 1)^2) + ((-1485:ℝ)/5812) * (t*(t - 1)^2) + ((-36:ℝ)/1453) * (t^2*(t - 1)^2) + ((693:ℝ)/5812) * (d) + ((-1035:ℝ)/2906) * (d*t) + ((99:ℝ)/5812) * (d*t^2)) ^ 2 +
      t * ((50370127:ℝ)/52308000) * ((1:ℝ) * (t*(t - 1)^2) + ((-10204668:ℝ)/50370127) * (t^2*(t - 1)^2) + ((-31297239:ℝ)/50370127) * (d) + ((-323154:ℝ)/606869) * (d*t) + ((3128571:ℝ)/50370127) * (d*t^2)) ^ 2 +
      t * ((11084448991:ℝ)/37777595250) * ((1:ℝ) * (t^2*(t - 1)^2) + ((-536817165:ℝ)/1007677181) * (d) + ((332836557:ℝ)/6333970852) * (d*t) + ((-12036327924:ℝ)/11084448991) * (d*t^2)) ^ 2 +
      t * ((253375779429:ℝ)/251919295250) * ((1:ℝ) * (d) + ((45362140075:ℝ)/506751558858) * (d*t) + ((-53218951343:ℝ)/168917186286) * (d*t^2)) ^ 2 +
      t * ((11819328269796671:ℝ)/11148534294876000) * ((1:ℝ) * (d*t) + ((-6133092271131648:ℝ)/11819328269796671) * (d*t^2)) ^ 2 +
      t * ((9790635901558001:ℝ)/11819328269796671000) * ((1:ℝ) * (d*t^2)) ^ 2 +
      d * ((1753:ℝ)/4500) * ((1:ℝ) * (1) + ((1143:ℝ)/3506) * (t) + ((495:ℝ)/1753) * (t^2) + ((-135:ℝ)/1753) * (t^3) + ((-288:ℝ)/1753) * (t^4) + ((-288:ℝ)/1753) * (d) + ((-72:ℝ)/1753) * (d*t) + ((216:ℝ)/1753) * (d*t^2)) ^ 2 +
      d * ((91658647:ℝ)/31554000) * ((1:ℝ) * (t) + ((36701676:ℝ)/91658647) * (t^2) + ((-30267216:ℝ)/91658647) * (t^3) + ((-7924320:ℝ)/91658647) * (t^4) + ((-3885408:ℝ)/91658647) * (d) + ((9693900:ℝ)/91658647) * (d*t) + ((799938:ℝ)/91658647) * (d*t^2)) ^ 2 +
      d * ((807182107451:ℝ)/412463911500) * ((1:ℝ) * (t^2) + ((-797244078771:ℝ)/1614364214902) * (t^3) + ((-12113790102:ℝ)/807182107451) * (t^4) + ((-2988468585:ℝ)/1614364214902) * (d) + ((50115765420:ℝ)/807182107451) * (d*t) + ((-17201822661:ℝ)/807182107451) * (d*t^2)) ^ 2 +
      d * ((6936945930823909:ℝ)/14529277934118000) * ((1:ℝ) * (t^3) + ((-3608514696823560:ℝ)/6936945930823909) * (t^4) + ((154314846653391:ℝ)/6936945930823909) * (d) + ((-3832540647944472:ℝ)/6936945930823909) * (d*t) + ((1924725309686460:ℝ)/6936945930823909) * (d*t^2)) ^ 2 +
      d * ((4999666728914551:ℝ)/1040541889623586350) * ((1:ℝ) * (t^4) + ((17294561844501285:ℝ)/9999333457829102) * (d) + ((-163678842631903728:ℝ)/24998333644572755) * (d*t) + ((-50142734641163019:ℝ)/24998333644572755) * (d*t^2)) ^ 2 +
      d * ((408920987180830609:ℝ)/2999800037348730600) * ((1:ℝ) * (d) + ((-2806314150725232354:ℝ)/2044604935904153045) * (d*t) + ((879027576405456951:ℝ)/2044604935904153045) * (d*t^2)) ^ 2 +
      d * ((435675874488156417347:ℝ)/1533453701928114783750) * ((1:ℝ) * (d*t) + ((-25905835652671407171:ℝ)/51255985233900754982) * (d*t^2)) ^ 2 +
      d * ((1111253083530274889621:ℝ)/192209944627127831182500) * ((1:ℝ) * (d*t^2)) ^ 2 +
      t * d * ((1217:ℝ)/500) * ((1:ℝ) * (1) + ((715:ℝ)/1217) * (t) + ((599:ℝ)/2434) * (t^2) + ((-527:ℝ)/1217) * (t^3) + ((23:ℝ)/2434) * (d) + ((38:ℝ)/1217) * (d*t)) ^ 2 +
      t * d * ((938573:ℝ)/273825) * ((1:ℝ) * (t) + ((200529:ℝ)/3754292) * (t^2) + ((-5634027:ℝ)/18771460) * (t^3) + ((1300599:ℝ)/18771460) * (d) + ((-187983:ℝ)/9385730) * (d*t)) ^ 2 +
      t * d * ((8906382499:ℝ)/8447157000) * ((1:ℝ) * (t^2) + ((-9066572649:ℝ)/17812764998) * (t^3) + ((116636895:ℝ)/1272340357) * (d) + ((-828129762:ℝ)/8906382499) * (d*t)) ^ 2 +
      t * d * ((18328104621713:ℝ)/1603148849820000) * ((1:ℝ) * (t^3) + ((240188144868:ℝ)/220820537611) * (d) + ((-89125717575096:ℝ)/18328104621713) * (d*t)) ^ 2 +
      t * d * ((5265926286997:ℝ)/11041026880550) * ((1:ℝ) * (d) + ((-57966344906273:ℝ)/105318525739940) * (d*t)) ^ 2 +
      t * d * ((387365507963483263:ℝ)/8741437636415020000) * ((1:ℝ) * (d*t)) ^ 2 := by
    unfold NA; ring
  rw [e]; positivity

/-- the multiplier value at `q = 0`, in the odds coordinate `u = x/(1-x)` -/
noncomputable def Gf (u : ℝ) : ℝ := (u - 1) / 24 + 25 * u * (u - 1) / (24 * (3 * (u - 1 / 6) ^ 2 + 35 / 12))

lemma polyA (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    (P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2)) ^ 2 ≤ 1 / 4 + Gf (P ^ 2) + Gf (S ^ 2) := by
  have h1 : 0 < 1 + P ^ 2 * S ^ 2 := by positivity
  have h2 : 0 < 3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12 := by positivity
  have h3 : 0 < 3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12 := by positivity
  rw [← sub_nonneg]
  have key : 1 / 4 + Gf (P ^ 2) + Gf (S ^ 2) - (P ^ 2 * S ^ 2 / (1 + P ^ 2 * S ^ 2)) ^ 2
      = 9 * NA (P * S) ((P - S) ^ 2) / (4 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)
          * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12) * (1 + P ^ 2 * S ^ 2) ^ 2) := by
    unfold Gf NA
    field_simp
    ring
  rw [key]
  have := sosA (P * S) ((P - S) ^ 2) (by positivity) (by positivity)
  positivity



/-- the `q = 0` value of the `α = 1/2` multiplier in the odds coordinate -/
noncomputable def Gh (u : ℝ) : ℝ := u * (u - 1) / (u ^ 2 + 6 * u + 1)

/-- `pade (a/b)` as a single fraction -/
lemma kpade (a b : ℝ) (hb : 0 < b) (hab : 0 < 2 * a + b) :
    pade (a / b) = (a - b) * (a + 5 * b) / (2 * b * (2 * a + b)) := by
  unfold pade
  field_simp
  try ring

noncomputable def kr0 (t : ℝ) : ℝ := (320*t^22 + 5120*t^21 + 38336*t^20 + 200320*t^19 + 790144*t^18 + 2334720*t^17 + 5646080*t^16 + 12754176*t^15 + 29979456*t^14 + 69683712*t^13 + 135852992*t^12 + 199319168*t^11 + 212009472*t^10 + 162096640*t^9 + 88595328*t^8 + 33987072*t^7 + 8694528*t^6 + 1308672*t^5 + 82944*t^4)

lemma kr0_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kr0 t := by unfold kr0; positivity

noncomputable def kc1 (t : ℝ) : ℝ := (640*t^23 + 8256*t^22 + 49280*t^21 + 231296*t^20 + 810880*t^19 + 2425920*t^18 + 7471360*t^17 + 23515776*t^16 + 66635776*t^15 + 158202560*t^14 + 306109312*t^13 + 488985216*t^12 + 661434752*t^11 + 742073024*t^10 + 645677568*t^9 + 409514880*t^8 + 184966272*t^7 + 60888576*t^6 + 14901504*t^5 + 2377728*t^4 + 165888*t^3)

lemma kc1_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc1 t := by unfold kc1; positivity

noncomputable def kc2 (t : ℝ) : ℝ := (480*t^22 + 6048*t^21 + 35424*t^20 + 177152*t^19 + 684064*t^18 + 2597536*t^17 + 9380160*t^16 + 31298112*t^15 + 89637824*t^14 + 218504160*t^13 + 449093408*t^12 + 769315968*t^11 + 1099716896*t^10 + 1273516512*t^9 + 1115763968*t^8 + 690173760*t^7 + 288224544*t^6 + 80755200*t^5 + 15701568*t^4 + 2018304*t^3 + 124416*t^2)

lemma kc2_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc2 t := by unfold kc2; positivity

noncomputable def kc3 (t : ℝ) : ℝ := (160*t^21 + 2288*t^20 + 13792*t^19 + 74624*t^18 + 335648*t^17 + 1461872*t^16 + 5632512*t^15 + 19185248*t^14 + 55768544*t^13 + 138232400*t^12 + 290656224*t^11 + 512025920*t^10 + 750256736*t^9 + 888750160*t^8 + 799908928*t^7 + 507702752*t^6 + 212414208*t^5 + 55926528*t^4 + 9222912*t^3 + 889344*t^2 + 41472*t^1)

lemma kc3_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc3 t := by unfold kc3; positivity

noncomputable def kc4 (t : ℝ) : ℝ := (20*t^20 + 480*t^19 + 3124*t^18 + 18480*t^17 + 102084*t^16 + 457760*t^15 + 1902896*t^14 + 6461600*t^13 + 19374556*t^12 + 48313280*t^11 + 103979860*t^10 + 186951600*t^9 + 279165900*t^8 + 339955200*t^7 + 314970056*t^6 + 206377920*t^5 + 88667616*t^4 + 22602240*t^3 + 3174624*t^2 + 207360*t^1 + 5184)

lemma kc4_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc4 t := by unfold kc4; positivity

noncomputable def kc5 (t : ℝ) : ℝ := (48*t^18 + 420*t^17 + 2632*t^16 + 18576*t^15 + 81728*t^14 + 377928*t^13 + 1257792*t^12 + 3968880*t^11 + 9897648*t^10 + 21984564*t^9 + 40207224*t^8 + 61537344*t^7 + 77129856*t^6 + 73784160*t^5 + 50200416*t^4 + 22118400*t^3 + 5598720*t^2 + 606528*t^1 + 20736)

lemma kc5_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc5 t := by unfold kc5; positivity

noncomputable def kc6 (t : ℝ) : ℝ := (35*t^16 + 196*t^15 + 1772*t^14 + 8988*t^13 + 39110*t^12 + 152908*t^11 + 434004*t^10 + 1266580*t^9 + 2536303*t^8 + 5378016*t^7 + 7595696*t^6 + 10783584*t^5 + 10019400*t^4 + 7390656*t^3 + 3294720*t^2 + 834624*t^1 + 50544)

lemma kc6_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc6 t := by unfold kc6; positivity

noncomputable def kc7 (t : ℝ) : ℝ := (14*t^14 + 48*t^13 + 642*t^12 + 1632*t^11 + 10922*t^10 + 22128*t^9 + 90470*t^8 + 150912*t^7 + 384144*t^6 + 528768*t^5 + 770256*t^4 + 829440*t^3 + 527904*t^2 + 311040*t^1 + 59616)

lemma kc7_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc7 t := by unfold kc7; positivity

noncomputable def kc8 (t : ℝ) : ℝ := (3*t^12 + 102*t^10 + 1383*t^8 + 9432*t^6 + 33048*t^4 + 51840*t^2 + 19440)

lemma kc8_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kc8 t := by unfold kc8; positivity

/-- the certificate numerator in `t = √(u₁u₂)`, `d = u₁ + u₂ - 2t` -/
noncomputable def KN (t d : ℝ) : ℝ := (t - 1)^2 * kr0 t + kc1 t * d^1 + kc2 t * d^2 + kc3 t * d^3 + kc4 t * d^4 + kc5 t * d^5 + kc6 t * d^6 + kc7 t * d^7 + kc8 t * d^8

lemma sosK (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) : 0 ≤ KN t d := by
  unfold KN
  have := kr0_nonneg t ht; have := kc1_nonneg t ht; have := kc2_nonneg t ht; have := kc3_nonneg t ht
  have := kc4_nonneg t ht; have := kc5_nonneg t ht; have := kc6_nonneg t ht; have := kc7_nonneg t ht
  have := kc8_nonneg t ht
  positivity

noncomputable def ns0 (s : ℝ) : ℝ := (19440*s^8 + 59616*s^7 + 50544*s^6 + 20736*s^5 + 5184*s^4)

noncomputable def ns1 (s : ℝ) : ℝ := (51840*s^8 + 527904*s^7 + 1117440*s^6 + 590976*s^5 + 141984*s^4 + 59904*s^3)

noncomputable def ns2 (s : ℝ) : ℝ := (33048*s^8 + 770256*s^7 + 4213320*s^6 + 5856480*s^5 + -151584*s^4 + -1097472*s^3 + 163392*s^2)

noncomputable def ns3 (s : ℝ) : ℝ := (9432*s^8 + 384144*s^7 + 3894320*s^6 + 12428352*s^5 + 4110056*s^4 + -22182688*s^3 + -11159520*s^2 + 72192*s^1)

noncomputable def ns4 (s : ℝ) : ℝ := (1383*s^8 + 90470*s^7 + 1479919*s^6 + 7939128*s^5 + 8492940*s^4 + -39727280*s^3 + -86971456*s^2 + -29312256*s^1 + -113664)

noncomputable def ns5 (s : ℝ) : ℝ := (102*s^8 + 10922*s^7 + 279108*s^6 + 2298168*s^5 + 4620880*s^4 + -20659840*s^3 + -97972480*s^2 + -120542464*s^1 + -24387072)

noncomputable def ns6 (s : ℝ) : ℝ := (3*s^8 + 642*s^7 + 27686*s^6 + 340344*s^5 + 1079116*s^4 + -4357520*s^3 + -33890416*s^2 + -70323456*s^1 + -52469760)

noncomputable def ns7 (s : ℝ) : ℝ := (14*s^7 + 1436*s^6 + 27800*s^5 + 127496*s^4 + -544832*s^3 + -5725216*s^2 + -13891200*s^1 + -9036800)

noncomputable def ns8 (s : ℝ) : ℝ := (35*s^6 + 1456*s^5 + 12564*s^4 + -9648*s^3 + -507168*s^2 + -2066816*s^1 + -2464768)

noncomputable def ns9 (s : ℝ) : ℝ := (48*s^5 + 1024*s^4 + 8544*s^3 + 32512*s^2 + 30080*s^1 + -42496)

noncomputable def ns10 (s : ℝ) : ℝ := (20*s^4 + 368*s^3 + 2448*s^2 + 6016*s^1 + 4096)

/-- the certificate numerator as a polynomial in `s = u₁ + u₂`, `p = u₁u₂` -/
noncomputable def NS (s p : ℝ) : ℝ := ns0 s * p^0 + ns1 s * p^1 + ns2 s * p^2 + ns3 s * p^3 + ns4 s * p^4 + ns5 s * p^5 + ns6 s * p^6 + ns7 s * p^7 + ns8 s * p^8 + ns9 s * p^9 + ns10 s * p^10

set_option maxHeartbeats 1000000 in
lemma NS_eq_KN (t d : ℝ) : NS (2 * t + d) (t ^ 2) = KN t d := by
  unfold NS KN ns0 ns1 ns2 ns3 ns4 ns5 ns6 ns7 ns8 ns9 ns10 kr0 kc1 kc2 kc3 kc4 kc5 kc6 kc7 kc8
  ring

/-- the Average-Prior-side inequality behind the Kong interpolation, in the odds coordinates. -/
lemma polyK (u₁ u₂ t d : ℝ) (h₁ : 0 < u₁) (h₂ : 0 < u₂) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hp : u₁ * u₂ = t ^ 2) (hs : u₁ + u₂ = 2 * t + d) :
    (u₁ * u₂ * (2 + (u₁ + u₂)) / ((u₁ + u₂) + 2 * (u₁ * u₂) + u₁ * u₂ * (2 + (u₁ + u₂)))) ^ 2
      + 1 / 2 * (u₁ * u₂ / (6 + u₁ * u₂) *
            pade ((6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂))) / ((2 + (u₁ + u₂)) * (6 + u₁ * u₂)))
          + 6 / (6 + u₁ * u₂) *
            pade ((6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂))) / (((u₁ + u₂) + 2 * (u₁ * u₂)) * (6 + u₁ * u₂))))
      ≤ 1 / 4 + Gh u₁ + Gh u₂ := by
  have hden : 0 < 4*(u₁*u₂ + 6)^2*(u₁ + u₂ + 2)*(u₁^2 + 6*u₁ + 1)*(u₂^2 + 6*u₂ + 1)*(2*u₁*u₂ + u₁ + u₂)*(u₁^2*u₂ + u₁*u₂^2 + 4*u₁*u₂ + u₁ + u₂)^2*(u₁^2*u₂ + u₁*u₂^2 + 10*u₁*u₂ + 6*u₁ + 6*u₂ + 4)*(2*u₁^2*u₂^2 + 3*u₁^2*u₂ + 3*u₁*u₂^2 + 40*u₁*u₂ + 18*u₁ + 18*u₂) := by positivity
  rw [← sub_nonneg]
  have key : 1 / 4 + Gh u₁ + Gh u₂ - ((u₁ * u₂ * (2 + (u₁ + u₂)) / ((u₁ + u₂) + 2 * (u₁ * u₂) + u₁ * u₂ * (2 + (u₁ + u₂)))) ^ 2
      + 1 / 2 * (u₁ * u₂ / (6 + u₁ * u₂) *
            pade ((6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂))) / ((2 + (u₁ + u₂)) * (6 + u₁ * u₂)))
          + 6 / (6 + u₁ * u₂) *
            pade ((6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂))) / (((u₁ + u₂) + 2 * (u₁ * u₂)) * (6 + u₁ * u₂)))))
      = NS (u₁ + u₂) (u₁ * u₂) / (4*(u₁*u₂ + 6)^2*(u₁ + u₂ + 2)*(u₁^2 + 6*u₁ + 1)*(u₂^2 + 6*u₂ + 1)*(2*u₁*u₂ + u₁ + u₂)*(u₁^2*u₂ + u₁*u₂^2 + 4*u₁*u₂ + u₁ + u₂)^2*(u₁^2*u₂ + u₁*u₂^2 + 10*u₁*u₂ + 6*u₁ + 6*u₂ + 4)*(2*u₁^2*u₂^2 + 3*u₁^2*u₂ + 3*u₁*u₂^2 + 40*u₁*u₂ + 18*u₁ + 18*u₂)) := by
    rw [kpade _ _ (by positivity) (by positivity), kpade _ _ (by positivity) (by positivity)]
    unfold Gh NS ns0 ns1 ns2 ns3 ns4 ns5 ns6 ns7 ns8 ns9 ns10
    field_simp
    ring
  rw [key, hs, hp, NS_eq_KN]
  have := sosK t d ht hd
  positivity


/-- the Kong value in the odds form -/
lemma kong_odds (b : ℝ) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    let x₁ := P ^ 2 / (1 + P ^ 2)
    let x₂ := S ^ 2 / (1 + S ^ 2)
    let m := (x₁ + x₂) / 2
    (1 - m) ^ b * x₁ * x₂ / ((1 - m) ^ b * x₁ * x₂ + m ^ b * (1 - x₁) * (1 - x₂))
      = P ^ 2 * S ^ 2 / (P ^ 2 * S ^ 2 + ((P ^ 2 + S ^ 2 + 2 * (P ^ 2 * S ^ 2)) / (2 + (P ^ 2 + S ^ 2))) ^ b) := by
  intro x₁ x₂ m
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have h2 : 0 < 1 + S ^ 2 := by positivity
  have em : m = (P ^ 2 + S ^ 2 + 2 * (P ^ 2 * S ^ 2)) / (2 * ((1 + P ^ 2) * (1 + S ^ 2))) := by
    simp only [m, x₁, x₂]; field_simp; ring
  have em1 : 1 - m = (2 + (P ^ 2 + S ^ 2)) / (2 * ((1 + P ^ 2) * (1 + S ^ 2))) := by
    rw [em]; field_simp; ring
  set z := (P ^ 2 + S ^ 2 + 2 * (P ^ 2 * S ^ 2)) / (2 + (P ^ 2 + S ^ 2)) with hz
  have hz0 : 0 < z := by positivity
  have hm1 : 0 < 1 - m := by rw [em1]; positivity
  have hmz : m = z * (1 - m) := by rw [em1, em, hz]; field_simp
  have hmb : m ^ b = z ^ b * (1 - m) ^ b := by
    conv_lhs => rw [hmz]
    rw [Real.mul_rpow hz0.le hm1.le]
  have ex1 : 1 - x₁ = 1 / (1 + P ^ 2) := by simp only [x₁]; field_simp; ring
  have ex2 : 1 - x₂ = 1 / (1 + S ^ 2) := by simp only [x₂]; field_simp; ring
  rw [hmb, ex1, ex2]
  have hc : 0 < (1 - m) ^ b := Real.rpow_pos_of_pos hm1 _
  have hzb : 0 < z ^ b := Real.rpow_pos_of_pos hz0 _
  simp only [x₁, x₂]
  field_simp

/-- `KL ≤ Padé`: the Bregman term of `ph`, bounded by a rational function -/
lemma breg_le (E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    ph (Real.log F) - ph (Real.log E) + 1 / 2 * (E / (6 + E)) * (Real.log E - Real.log F)
      ≤ 1 / 2 * (E / (6 + E) * pade (E * (6 + F) / (F * (6 + E)))
          + 6 / (6 + E) * pade ((6 + F) / (6 + E))) := by
  unfold ph
  rw [Real.exp_log hE, Real.exp_log hF]
  have y1 : 0 < E * (6 + F) / (F * (6 + E)) := by positivity
  have y2 : 0 < (6 + F) / (6 + E) := by positivity
  have l1 := log_le_pade y1
  have l2 := log_le_pade y2
  have e1 : Real.log (E * (6 + F) / (F * (6 + E)))
      = Real.log E - Real.log F + Real.log ((6 + F) / (6 + E)) := by
    rw [show E * (6 + F) / (F * (6 + E)) = (E / F) * ((6 + F) / (6 + E)) by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_div hE.ne' hF.ne']
  have e2 : Real.log (1 + F / 6) - Real.log (1 + E / 6) = Real.log ((6 + F) / (6 + E)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have w1 : 0 ≤ E / (6 + E) := by positivity
  have w2 : 0 ≤ 6 / (6 + E) := by positivity
  have ws : E / (6 + E) + 6 / (6 + E) = 1 := by
    rw [← add_div, add_comm E 6, div_self (ne_of_gt (by positivity))]
  have k1 := mul_le_mul_of_nonneg_left l1 w1
  have k2 := mul_le_mul_of_nonneg_left l2 w2
  rw [e1] at k1
  set pE := E / (6 + E)
  set Y := Real.log ((6 + F) / (6 + E))
  have m1 : pE * (Real.log E - Real.log F + Y) = pE * (Real.log E - Real.log F) + pE * Y := by ring
  have m2 : pE * Y + 6 / (6 + E) * Y = Y := by rw [← add_mul, ws, one_mul]
  have m3 : 1 / 2 * pE * (Real.log E - Real.log F) = 1 / 2 * (pE * (Real.log E - Real.log F)) := by ring
  rw [m3]
  linarith

/-- the core `q = 0` inequality for the Kong family, `0 ≤ b ≤ 1` -/
lemma coreK {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    (P ^ 2 * S ^ 2 / (P ^ 2 * S ^ 2 + ((P ^ 2 + S ^ 2 + 2 * (P ^ 2 * S ^ 2)) / (2 + (P ^ 2 + S ^ 2))) ^ b)) ^ 2
      ≤ b * (1 / 4 + Gh (P ^ 2) + Gh (S ^ 2)) + (1 - b) * (1 / 4 + Gf (P ^ 2) + Gf (S ^ 2)) := by
  set u₁ := P ^ 2 with hu₁
  set u₂ := S ^ 2 with hu₂
  have h₁ : 0 < u₁ := by positivity
  have h₂ : 0 < u₂ := by positivity
  set E := u₁ * u₂ with hE
  have hE0 : 0 < E := by positivity
  set z := (u₁ + u₂ + 2 * (u₁ * u₂)) / (2 + (u₁ + u₂)) with hz
  have hz0 : 0 < z := by positivity
  set L := Real.log E with hL
  set K := Real.log z with hK
  have eL : Real.exp L = E := Real.exp_log hE0
  have eK : Real.exp K = z := Real.exp_log hz0
  have hzb : z ^ b = Real.exp (b * K) := by rw [Real.rpow_def_of_pos hz0, hK]; ring_nf
  -- the Kong value is `Gl (L - bK)`
  have eG : (E / (E + z ^ b)) ^ 2 = Gl (L - b * K) := by
    unfold Gl
    rw [Real.exp_sub, eL, hzb]
    have : 0 < Real.exp (b * K) := Real.exp_pos _
    field_simp
    try ring
  -- `F = e^{L-K}` is the Average-Prior odds
  set F := E / z with hF
  have hF0 : 0 < F := by positivity
  have eLK : Real.exp (L - K) = F := by rw [Real.exp_sub, eL, eK]
  have hLK : Real.log F = L - K := by rw [← eLK, Real.log_exp]
  -- convexity
  have w1 : 0 ≤ 1 - b := by linarith
  have hconv := convex_Hl.2 (mem_univ L) (mem_univ (L - K)) w1 hb0 (by ring)
  simp only [smul_eq_mul] at hconv
  rw [show (1 - b) * L + b * (L - K) = L - b * K by ring] at hconv
  unfold Hl at hconv
  have tg := ph_tangent (L - b * K) L
  rw [eL] at tg
  have br := breg_le E F hE0 hF0
  rw [hLK, ← hL] at br
  have hKs : Real.log E - (L - K) = K := by rw [← hL]; ring
  rw [hKs] at br
  -- the two endpoint inequalities
  have cA := polyA P S hP hS
  rw [← hu₁, ← hu₂] at cA
  have cK := polyK u₁ u₂ (P * S) ((P - S) ^ 2) h₁ h₂ (by positivity) (by positivity)
    (by rw [hu₁, hu₂]; ring) (by rw [hu₁, hu₂]; ring)
  have eGL : Gl L = (u₁ * u₂ / (1 + u₁ * u₂)) ^ 2 := by unfold Gl; rw [eL]
  have eGLK : Gl (L - K) = (u₁ * u₂ * (2 + (u₁ + u₂)) /
      ((u₁ + u₂) + 2 * (u₁ * u₂) + u₁ * u₂ * (2 + (u₁ + u₂)))) ^ 2 := by
    unfold Gl; rw [eLK, hF, hz, hE]
    have : 0 < u₁ + u₂ + 2 * (u₁ * u₂) := by positivity
    field_simp
    try ring
  have eY1 : E * (6 + F) / (F * (6 + E)) = (6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂)))
      / ((2 + (u₁ + u₂)) * (6 + u₁ * u₂)) := by
    rw [hF, hz, hE]
    have : 0 < u₁ + u₂ + 2 * (u₁ * u₂) := by positivity
    field_simp
    try ring
  have eY2 : (6 + F) / (6 + E) = (6 * ((u₁ + u₂) + 2 * (u₁ * u₂)) + u₁ * u₂ * (2 + (u₁ + u₂)))
      / (((u₁ + u₂) + 2 * (u₁ * u₂)) * (6 + u₁ * u₂)) := by
    rw [hF, hz, hE]
    have : 0 < u₁ + u₂ + 2 * (u₁ * u₂) := by positivity
    field_simp
    try ring
  rw [eY1, eY2] at br
  rw [eG]
  rw [← eGL] at cA
  rw [← eGLK] at cK
  have tg' : ph L - 1 / 2 * (E / (6 + E)) * (b * K) ≤ ph (L - b * K) := by
    have : L - b * K - L = -(b * K) := by ring
    rw [this] at tg; linarith
  have hb := mul_le_mul_of_nonneg_left br hb0
  have hcA := mul_le_mul_of_nonneg_left cA w1
  have hcK := mul_le_mul_of_nonneg_left cK hb0
  have eGL' : Gl L = (u₁ * u₂ / (1 + u₁ * u₂)) ^ 2 := eGL
  nlinarith [hconv, tg', hb, hcA, hcK]

lemma core_x {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2)) /
      ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2))
        + ((P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (1 - P ^ 2 / (1 + P ^ 2))
          * (1 - S ^ 2 / (1 + S ^ 2)))) ^ 2
      ≤ b * (1 / 4 + Gh (P ^ 2) + Gh (S ^ 2)) + (1 - b) * (1 / 4 + Gf (P ^ 2) + Gf (S ^ 2)) := by
  have e := kong_odds b P S hP hS
  simp only at e
  rw [e]
  exact coreK hb0 hb1 P S hP hS

end KongC

theorem kong_core_ineq_aux (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2)) /
      ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2))
        + ((P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (1 - P ^ 2 / (1 + P ^ 2))
          * (1 - S ^ 2 / (1 + S ^ 2)))) ^ 2
      ≤ b * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (1 - b) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) :=
  KongC.core_x hb0 hb1 P S hP hS

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2)) /
      ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2))
        + ((P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (1 - P ^ 2 / (1 + P ^ 2))
          * (1 - S ^ 2 / (1 + S ^ 2)))) ^ 2
      ≤ b * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (1 - b) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) :=
  kong_core_ineq_aux b hb0 hb1 P S hP hS
