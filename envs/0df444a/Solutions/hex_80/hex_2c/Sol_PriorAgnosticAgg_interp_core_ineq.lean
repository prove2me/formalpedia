-- Prove2me | solution 1 for PriorAgnosticAgg.interp_core_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:30:20.281601+00:00
-- url     : https://prove2.me/submissions/7950fe88-23e4-47dd-8cc2-309ea7711dc0

import Mathlib

namespace PriorAgnosticAgg

namespace CoreI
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

lemma polyH (P S : ℝ) (hP : 0 ≤ P) (hS : 0 ≤ S) :
    (P * S / (1 + P * S)) ^ 2 ≤ 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) := by
  have h1 : 0 < 1 + P * S := by positivity
  have h2 : 0 < (P ^ 2) ^ 2 + 6 * P ^ 2 + 1 := by positivity
  have h3 : 0 < (S ^ 2) ^ 2 + 6 * S ^ 2 + 1 := by positivity
  rw [← sub_nonneg]
  have key : 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) - (P * S / (1 + P * S)) ^ 2
      = (2 * (P*S)^4 * (P-S)^2 + (P*S)^2 * (P^2-S^2)^2 + 52 * (P*S)^3 * (P-S)^2
          + 10 * (P*S) * (P^2-S^2)^2 + 4 * (P*S)^2 * (P-S)^2 + 5 * (P^2-S^2)^2
          + 4 * (P*S) * (P-S)^2 + 2 * (P-S)^2
          + (P*S-1)^2 * (5*(P*S)^4 + 32*(P*S)^3 + 18*(P*S)^2 + 8*(P*S) + 1))
        / (4 * (1 + P * S) ^ 2 * ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1) * ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1)) := by
    unfold Gh
    field_simp
    ring
  rw [key]; positivity

lemma c2_aux (t : ℝ) (ht : 5 ≤ t) : 0 ≤ 5*t^5 - 21*t^4 - 6*t^3 - 10*t^2 + t - 1 := by
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ, 0 ≤ τ ∧ t = 5 + τ := ⟨t - 5, by linarith, by ring⟩
  have e : 5*(5+τ)^5 - 21*(5+τ)^4 - 6*(5+τ)^3 - 10*(5+τ)^2 + (5+τ) - 1
      = 5*τ^5 + 104*τ^4 + 824*τ^3 + 3000*τ^2 + 4576*τ + 1504 := by ring
  rw [e]; positivity

/-- for large `PS` the `α = 1/2` multiplier already dominates `f_1²` -/
lemma polyC2 (P S : ℝ) (hP : 0 < P) (hS : 0 < S) (h5 : 5 ≤ P * S) :
    ((P * S) ^ 2 / (1 + (P * S) ^ 2)) ^ 2 ≤ 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) := by
  have h1 : 0 < 1 + (P * S) ^ 2 := by positivity
  have h2 : 0 < (P ^ 2) ^ 2 + 6 * P ^ 2 + 1 := by positivity
  have h3 : 0 < (S ^ 2) ^ 2 + 6 * S ^ 2 + 1 := by positivity
  have a0 := c2_aux (P * S) h5
  have a1 : 0 ≤ P * S - 1 := by linarith
  rw [← sub_nonneg]
  have key : 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) - ((P * S) ^ 2 / (1 + (P * S) ^ 2)) ^ 2
      = ((P * S - 1) * ((P*S)^2 + 6*(P*S) + 1) * (5*(P*S)^5 - 21*(P*S)^4 - 6*(P*S)^3 - 10*(P*S)^2 + (P*S) - 1)
          + 2 * ((P*S) + 1) * ((P*S)^5 + (P*S)^4 + 14*(P*S)^3 + 6*(P*S)^2 + 9*(P*S) + 1) * (P - S) ^ 2
          + ((P*S)^4 + 10*(P*S)^2 + 5) * ((P - S) ^ 2) ^ 2)
        / (4 * (1 + (P * S) ^ 2) ^ 2 * ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1) * ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1)) := by
    unfold Gh
    field_simp
    ring
  rw [key]; positivity

lemma cs_p8 (t : ℝ) (h0 : 0 ≤ t) (h5 : t ≤ 5) : t^8 - 4*t^7 - 12*t^6 - 94*t^5 + 194*t^4 - 632*t^3 - 737*t^2 - 408*t - 108 ≤ 0 := by
  have h5' : 0 ≤ 5 - t := by linarith
  have e : -(t^8 - 4*t^7 - 12*t^6 - 94*t^5 + 194*t^4 - 632*t^3 - 737*t^2 - 408*t - 108) =
      (108:ℝ) * ((1:ℝ) * (1) + ((-36529:ℝ)/36000) * (t) + ((-889:ℝ)/10800) * (t^2) + ((497:ℝ)/4000) * (t^3) + ((-811:ℝ)/54000) * (t^4)) ^ 2 +
      ((11359649759:ℝ)/12000000) * ((1:ℝ) * (t) + ((-4122778810:ℝ)/34078949277) * (t^2) + ((-2271453783:ℝ)/11359649759) * (t^3) + ((1255505962:ℝ)/34078949277) * (t^4)) ^ 2 +
      ((265589453074003:ℝ)/227192995180) * ((1:ℝ) * (t^2) + ((-22280235778386809:ℝ)/39838417961100450) * (t^3) + ((2863810471232717:ℝ)/39838417961100450) * (t^4)) ^ 2 +
      ((19054017434690078964901:ℝ)/119515253883301350000) * ((1:ℝ) * (t^3) + ((-3785560214719572351793:ℝ)/19054017434690078964901) * (t^4)) ^ 2 +
      ((46502551962454643637555947:ℝ)/47635043586725197412252500) * ((1:ℝ) * (t^4)) ^ 2 +
      t * (5 - t) * ((313587:ℝ)/2500) * ((1:ℝ) * (1) + ((-44405:ℝ)/313587) * (t) + ((-137090:ℝ)/313587) * (t^2) + ((82165:ℝ)/627174) * (t^3)) ^ 2 +
      t * (5 - t) * ((8256270299:ℝ)/31358700) * ((1:ℝ) * (t) + ((-16532144609:ℝ)/41281351495) * (t^2) + ((1747301972:ℝ)/41281351495) * (t^3)) ^ 2 +
      t * (5 - t) * ((725820242003174:ℝ)/5160168936875) * ((1:ℝ) * (t^2) + ((-1533690917989447:ℝ)/5806561936025392) * (t^3)) ^ 2 +
      t * (5 - t) * ((92371735753749423829:ℝ)/29032809680126960000) * ((1:ℝ) * (t^3)) ^ 2 := by ring
  have : 0 ≤ (108:ℝ) * ((1:ℝ) * (1) + ((-36529:ℝ)/36000) * (t) + ((-889:ℝ)/10800) * (t^2) + ((497:ℝ)/4000) * (t^3) + ((-811:ℝ)/54000) * (t^4)) ^ 2 +
      ((11359649759:ℝ)/12000000) * ((1:ℝ) * (t) + ((-4122778810:ℝ)/34078949277) * (t^2) + ((-2271453783:ℝ)/11359649759) * (t^3) + ((1255505962:ℝ)/34078949277) * (t^4)) ^ 2 +
      ((265589453074003:ℝ)/227192995180) * ((1:ℝ) * (t^2) + ((-22280235778386809:ℝ)/39838417961100450) * (t^3) + ((2863810471232717:ℝ)/39838417961100450) * (t^4)) ^ 2 +
      ((19054017434690078964901:ℝ)/119515253883301350000) * ((1:ℝ) * (t^3) + ((-3785560214719572351793:ℝ)/19054017434690078964901) * (t^4)) ^ 2 +
      ((46502551962454643637555947:ℝ)/47635043586725197412252500) * ((1:ℝ) * (t^4)) ^ 2 +
      t * (5 - t) * ((313587:ℝ)/2500) * ((1:ℝ) * (1) + ((-44405:ℝ)/313587) * (t) + ((-137090:ℝ)/313587) * (t^2) + ((82165:ℝ)/627174) * (t^3)) ^ 2 +
      t * (5 - t) * ((8256270299:ℝ)/31358700) * ((1:ℝ) * (t) + ((-16532144609:ℝ)/41281351495) * (t^2) + ((1747301972:ℝ)/41281351495) * (t^3)) ^ 2 +
      t * (5 - t) * ((725820242003174:ℝ)/5160168936875) * ((1:ℝ) * (t^2) + ((-1533690917989447:ℝ)/5806561936025392) * (t^3)) ^ 2 +
      t * (5 - t) * ((92371735753749423829:ℝ)/29032809680126960000) * ((1:ℝ) * (t^3)) ^ 2 := by positivity
  linarith

lemma cs_p10 (t : ℝ) (h0 : 0 ≤ t) (h5 : t ≤ 5) : 3*t^10 - 6*t^9 - 11*t^8 - 86*t^7 - 1562*t^6 - 2910*t^5 - 8355*t^4 - 8742*t^3 - 5031*t^2 - 1416*t - 108 ≤ 0 := by
  have h5' : 0 ≤ 5 - t := by linarith
  have e : -(3*t^10 - 6*t^9 - 11*t^8 - 86*t^7 - 1562*t^6 - 2910*t^5 - 8355*t^4 - 8742*t^3 - 5031*t^2 - 1416*t - 108) =
      (108:ℝ) * ((1:ℝ) * (1) + ((-101771:ℝ)/27000) * (t) + ((137:ℝ)/720) * (t^2) + ((-67499:ℝ)/108000) * (t^3) + ((84031:ℝ)/108000) * (t^4) + ((-3413:ℝ)/27000) * (t^5)) ^ 2 +
      ((50736937859:ℝ)/6750000) * ((1:ℝ) * (t) + ((-46439985975:ℝ)/101473875718) * (t^2) + ((-4252546729:ℝ)/202947751436) * (t^3) + ((2379124901:ℝ)/202947751436) * (t^4) + ((28205327:ℝ)/50736937859) * (t^5)) ^ 2 +
      ((1199205319637697127:ℝ)/101473875718000) * ((1:ℝ) * (t^2) + ((-476130408866673973:ℝ)/2398410639275394254) * (t^3) + ((-334694665301671831:ℝ)/2398410639275394254) * (t^4) + ((33402664319373947:ℝ)/1199205319637697127) * (t^5)) ^ 2 +
      ((4273347567239561984540117:ℝ)/299801329909424281750) * ((1:ℝ) * (t^3) + ((-45771803340668233350610189:ℝ)/85466951344791239690802340) * (t^4) + ((2868255454777443324812499:ℝ)/42733475672395619845401170) * (t^5)) ^ 2 +
      ((687520968568726110265152843137017:ℝ)/427334756723956198454011700000) * ((1:ℝ) * (t^4) + ((-137192189538390975406070436310754:ℝ)/687520968568726110265152843137017) * (t^5)) ^ 2 +
      ((23501530297102126733142516566714804231:ℝ)/6875209685687261102651528431370170000) * ((1:ℝ) * (t^5)) ^ 2 +
      t * (5 - t) * ((278771:ℝ)/625) * ((1:ℝ) * (1) + ((-1807535:ℝ)/2230168) * (t) + ((-372375:ℝ)/557542) * (t^2) + ((166055:ℝ)/278771) * (t^3) + ((-296345:ℝ)/2230168) * (t^4)) ^ 2 +
      t * (5 - t) * ((1490011457239:ℝ)/446033600) * ((1:ℝ) * (t) + ((-1658481808116:ℝ)/7450057286195) * (t^2) + ((-1780666046464:ℝ)/7450057286195) * (t^3) + ((526243610589:ℝ)/7450057286195) * (t^4)) ^ 2 +
      t * (5 - t) * ((6110214360434553449:ℝ)/1862514321548750) * ((1:ℝ) * (t^2) + ((-4213517327035112029:ℝ)/12220428720869106898) * (t^3) + ((728564636684221923:ℝ)/24440857441738213796) * (t^4)) ^ 2 +
      t * (5 - t) * ((48394622469909396519240701:ℝ)/30551071802172767245000) * ((1:ℝ) * (t^3) + ((-24655806436964369950382493:ℝ)/96789244939818793038481402) * (t^4)) ^ 2 +
      t * (5 - t) * ((3712570082135101728984252249529:ℝ)/241973112349546982596203505000) * ((1:ℝ) * (t^4)) ^ 2 := by ring
  have : 0 ≤ (108:ℝ) * ((1:ℝ) * (1) + ((-101771:ℝ)/27000) * (t) + ((137:ℝ)/720) * (t^2) + ((-67499:ℝ)/108000) * (t^3) + ((84031:ℝ)/108000) * (t^4) + ((-3413:ℝ)/27000) * (t^5)) ^ 2 +
      ((50736937859:ℝ)/6750000) * ((1:ℝ) * (t) + ((-46439985975:ℝ)/101473875718) * (t^2) + ((-4252546729:ℝ)/202947751436) * (t^3) + ((2379124901:ℝ)/202947751436) * (t^4) + ((28205327:ℝ)/50736937859) * (t^5)) ^ 2 +
      ((1199205319637697127:ℝ)/101473875718000) * ((1:ℝ) * (t^2) + ((-476130408866673973:ℝ)/2398410639275394254) * (t^3) + ((-334694665301671831:ℝ)/2398410639275394254) * (t^4) + ((33402664319373947:ℝ)/1199205319637697127) * (t^5)) ^ 2 +
      ((4273347567239561984540117:ℝ)/299801329909424281750) * ((1:ℝ) * (t^3) + ((-45771803340668233350610189:ℝ)/85466951344791239690802340) * (t^4) + ((2868255454777443324812499:ℝ)/42733475672395619845401170) * (t^5)) ^ 2 +
      ((687520968568726110265152843137017:ℝ)/427334756723956198454011700000) * ((1:ℝ) * (t^4) + ((-137192189538390975406070436310754:ℝ)/687520968568726110265152843137017) * (t^5)) ^ 2 +
      ((23501530297102126733142516566714804231:ℝ)/6875209685687261102651528431370170000) * ((1:ℝ) * (t^5)) ^ 2 +
      t * (5 - t) * ((278771:ℝ)/625) * ((1:ℝ) * (1) + ((-1807535:ℝ)/2230168) * (t) + ((-372375:ℝ)/557542) * (t^2) + ((166055:ℝ)/278771) * (t^3) + ((-296345:ℝ)/2230168) * (t^4)) ^ 2 +
      t * (5 - t) * ((1490011457239:ℝ)/446033600) * ((1:ℝ) * (t) + ((-1658481808116:ℝ)/7450057286195) * (t^2) + ((-1780666046464:ℝ)/7450057286195) * (t^3) + ((526243610589:ℝ)/7450057286195) * (t^4)) ^ 2 +
      t * (5 - t) * ((6110214360434553449:ℝ)/1862514321548750) * ((1:ℝ) * (t^2) + ((-4213517327035112029:ℝ)/12220428720869106898) * (t^3) + ((728564636684221923:ℝ)/24440857441738213796) * (t^4)) ^ 2 +
      t * (5 - t) * ((48394622469909396519240701:ℝ)/30551071802172767245000) * ((1:ℝ) * (t^3) + ((-24655806436964369950382493:ℝ)/96789244939818793038481402) * (t^4)) ^ 2 +
      t * (5 - t) * ((3712570082135101728984252249529:ℝ)/241973112349546982596203505000) * ((1:ℝ) * (t^4)) ^ 2 := by positivity
  linarith

lemma cs_q2 (t : ℝ) (h0 : 0 ≤ t) (h5 : t ≤ 5) : 0 ≤ -t^8 + 4*t^7 + 8*t^6 + 70*t^5 + 610*t^4 + 1032*t^3 + 2609*t^2 + 2184*t + 540 := by
  have h5' : 0 ≤ 5 - t := by linarith
  have e : -t^8 + 4*t^7 + 8*t^6 + 70*t^5 + 610*t^4 + 1032*t^3 + 2609*t^2 + 2184*t + 540 =
      (540:ℝ) * ((1:ℝ) * (1) + ((-145483:ℝ)/180000) * (t) + ((-17383:ℝ)/540000) * (t^2) + ((21743:ℝ)/540000) * (t^3) + ((-509:ℝ)/270000) * (t^4)) ^ 2 +
      ((205398032711:ℝ)/60000000) * ((1:ℝ) * (t) + ((-104033630989:ℝ)/616194098133) * (t^2) + ((-98313383131:ℝ)/616194098133) * (t^3) + ((18898778306:ℝ)/616194098133) * (t^4)) ^ 2 +
      ((1679848161825522799:ℝ)/385121311333125) * ((1:ℝ) * (t^2) + ((-7267710440842083871:ℝ)/13438785294604182392) * (t^3) + ((916232879354991741:ℝ)/13438785294604182392) * (t^4)) ^ 2 +
      ((38307254256611321156867731:ℝ)/67193926473020911960000) * ((1:ℝ) * (t^3) + ((-586905504597534386061029:ℝ)/2946711865893178550528287) * (t^4)) ^ 2 +
      ((4822652034486969502770590629:ℝ)/2210033899419883912896215250) * ((1:ℝ) * (t^4)) ^ 2 +
      t * (5 - t) * ((1528449:ℝ)/2500) * ((1:ℝ) * (1) + ((-20035:ℝ)/235146) * (t) + ((-610250:ℝ)/1528449) * (t^2) + ((57660:ℝ)/509483) * (t^3)) ^ 2 +
      t * (5 - t) * ((1041925015727:ℝ)/1175730000) * ((1:ℝ) * (t) + ((-378340393120:ℝ)/1041925015727) * (t^2) + ((30182545080:ℝ)/1041925015727) * (t^3)) ^ 2 +
      t * (5 - t) * ((18016535417909451741:ℝ)/33862563011127500) * ((1:ℝ) * (t^2) + ((-3002066326085930365:ℝ)/12011023611939634494) * (t^3)) ^ 2 +
      t * (5 - t) * ((149798876763716428588373:ℝ)/20018372686566057490000) * ((1:ℝ) * (t^3)) ^ 2 := by ring
  rw [e]; positivity

/-- the strengthened `α = 1/2` certificate on `PS ≤ 5`, with the convexity correction `β̄` -/
lemma polyCs (P S : ℝ) (hP : 0 < P) (hS : 0 < S) (h5 : P * S ≤ 5) :
    (P * S / (1 + P * S)) ^ 2 + 1 / 2 * ((P * S) ^ 2 / (6 + (P * S) ^ 2) * pade (P * S)
      + pade ((1 + P * S / 6) / (1 + (P * S) ^ 2 / 6))) ≤ 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) := by
  have ht : 0 ≤ P * S := by positivity
  have a0 := cs_p8 (P * S) ht h5
  have a1 := cs_p10 (P * S) ht h5
  have a2 := cs_q2 (P * S) ht h5
  have h1 : 0 < 1 + P * S := by positivity
  have h2 : 0 < (P ^ 2) ^ 2 + 6 * P ^ 2 + 1 := by positivity
  have h3 : 0 < (S ^ 2) ^ 2 + 6 * S ^ 2 + 1 := by positivity
  have hb : pade ((1 + P * S / 6) / (1 + (P * S) ^ 2 / 6))
      = P * S * (1 - P * S) * (5 * (P * S) ^ 2 + P * S + 36)
        / (2 * (6 + (P * S) ^ 2) * ((P * S) ^ 2 + 2 * (P * S) + 18)) := by
    unfold pade
    have : 0 < (P * S) ^ 2 + 2 * (P * S) + 18 := by positivity
    field_simp
    ring
  rw [hb, ← sub_nonneg]
  have key : 1 / 4 + Gh (P ^ 2) + Gh (S ^ 2) - ((P * S / (1 + P * S)) ^ 2 + 1 / 2 *
      ((P * S) ^ 2 / (6 + (P * S) ^ 2) * pade (P * S)
        + P * S * (1 - P * S) * (5 * (P * S) ^ 2 + P * S + 36)
          / (2 * (6 + (P * S) ^ 2) * ((P * S) ^ 2 + 2 * (P * S) + 18))))
      = ((P * S - 1) ^ 2 * ((P*S)^2 + 6*(P*S) + 1) * (-((P*S)^8 - 4*(P*S)^7 - 12*(P*S)^6 - 94*(P*S)^5 + 194*(P*S)^4 - 632*(P*S)^3 - 737*(P*S)^2 - 408*(P*S) - 108))
          + 2 * (-(3*(P*S)^10 - 6*(P*S)^9 - 11*(P*S)^8 - 86*(P*S)^7 - 1562*(P*S)^6 - 2910*(P*S)^5 - 8355*(P*S)^4 - 8742*(P*S)^3 - 5031*(P*S)^2 - 1416*(P*S) - 108)) * (P - S) ^ 2
          + (-(P*S)^8 + 4*(P*S)^7 + 8*(P*S)^6 + 70*(P*S)^5 + 610*(P*S)^4 + 1032*(P*S)^3 + 2609*(P*S)^2 + 2184*(P*S) + 540) * ((P - S) ^ 2) ^ 2)
        / (4 * (1 + P * S) ^ 2 * ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1) * ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1)
          * (6 + (P * S) ^ 2) * (2 * (P * S) + 1) * ((P * S) ^ 2 + 2 * (P * S) + 18)) := by
    unfold Gh pade
    have : 0 < (P * S) ^ 2 + 2 * (P * S) + 18 := by positivity
    field_simp
    ring
  rw [key]
  have n0 : 0 ≤ -((P*S)^8 - 4*(P*S)^7 - 12*(P*S)^6 - 94*(P*S)^5 + 194*(P*S)^4 - 632*(P*S)^3 - 737*(P*S)^2 - 408*(P*S) - 108) := by linarith
  have n1 : 0 ≤ -(3*(P*S)^10 - 6*(P*S)^9 - 11*(P*S)^8 - 86*(P*S)^7 - 1562*(P*S)^6 - 2910*(P*S)^5 - 8355*(P*S)^4 - 8742*(P*S)^3 - 5031*(P*S)^2 - 1416*(P*S) - 108) := by linarith
  positivity

/-- the core `q = 0` inequality for `1/2 ≤ α ≤ 1`, with the interpolated multiplier -/
lemma core0 {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((P * S) ^ (2 * α) / (1 + (P * S) ^ (2 * α))) ^ 2 ≤
      (2 - 2 * α) * (1 / 4 + Gh (P ^ 2) + Gh (S ^ 2))
        + (2 * α - 1) * (1 / 4 + Gf (P ^ 2) + Gf (S ^ 2)) := by
  have hs : 0 < P * S := mul_pos hP hS
  have cH := polyH P S hP.le hS.le
  have cA := polyA P S hP hS
  rw [show P ^ 2 * S ^ 2 = (P * S) ^ 2 by ring] at cA
  set s := P * S with hsdef
  set y := s ^ (2 * α) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hs _
  have w1 : 0 ≤ 2 - 2 * α := by linarith
  have w2 : 0 ≤ 2 * α - 1 := by linarith
  by_cases h5 : 5 ≤ s
  · have hys : y ≤ s ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ s by linarith) (show 2 * α ≤ 2 by linarith)
      rwa [Real.rpow_two] at this
    have mono : (y / (1 + y)) ^ 2 ≤ (s ^ 2 / (1 + s ^ 2)) ^ 2 := by
      have : y / (1 + y) ≤ s ^ 2 / (1 + s ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2
    have C2 := polyC2 P S hP hS h5
    rw [← hsdef] at C2
    nlinarith [mul_le_mul_of_nonneg_left C2 w1, mul_le_mul_of_nonneg_left cA w2]
  · push Not at h5
    have Cs := polyCs P S hP hS h5.le
    rw [← hsdef] at Cs
    set Lg := Real.log s with hL
    have hconv := convex_Hl.2 (mem_univ Lg) (mem_univ (2 * Lg)) w1 w2 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [show (2 - 2 * α) * Lg + (2 * α - 1) * (2 * Lg) = 2 * α * Lg by ring] at hconv
    have e0 : Real.exp Lg = s := Real.exp_log hs
    have e1 : Real.exp (2 * Lg) = s ^ 2 := by
      rw [show 2 * Lg = Lg + Lg by ring, Real.exp_add, e0]; ring
    have eα : Real.exp (2 * α * Lg) = y := by
      rw [hy, Real.rpow_def_of_pos hs, hL]; ring_nf
    have tg := ph_tangent (2 * α * Lg) (2 * Lg)
    unfold Hl Gl at hconv
    rw [e0, e1, eα] at hconv
    rw [e1] at tg
    have hLp : Lg ≤ pade s := log_le_pade hs
    have hbp : Real.log ((1 + s / 6) / (1 + s ^ 2 / 6)) ≤ pade ((1 + s / 6) / (1 + s ^ 2 / 6)) :=
      log_le_pade (by positivity)
    have phd : ph Lg - ph (2 * Lg) = 1 / 2 * Real.log ((1 + s / 6) / (1 + s ^ 2 / 6)) := by
      unfold ph; rw [e0, e1, Real.log_div (by positivity) (by positivity)]; ring
    have ha : 0 ≤ s ^ 2 / (6 + s ^ 2) := by positivity
    have hLa : s ^ 2 / (6 + s ^ 2) * Lg ≤ s ^ 2 / (6 + s ^ 2) * pade s :=
      mul_le_mul_of_nonneg_left hLp ha
    -- bracket: ph Lg - ph (2Lg) + (1/2) a Lg ≤ β̄
    have br : ph Lg - ph (2 * Lg) + 1 / 2 * (s ^ 2 / (6 + s ^ 2)) * Lg
        ≤ 1 / 2 * (s ^ 2 / (6 + s ^ 2) * pade s + pade ((1 + s / 6) / (1 + s ^ 2 / 6))) := by
      rw [phd]; nlinarith
    have tg' : ph (2 * Lg) - (2 - 2 * α) * (1 / 2 * (s ^ 2 / (6 + s ^ 2)) * Lg) ≤ ph (2 * α * Lg) := by
      have : (2 * α * Lg - 2 * Lg) = -((2 - 2 * α) * Lg) := by ring
      rw [this] at tg
      have e6 : s ^ 2 / (6 + s ^ 2) = s ^ 2 / (6 + s ^ 2) := rfl
      nlinarith
    have hb2 := mul_le_mul_of_nonneg_left br w1
    have hCs := mul_le_mul_of_nonneg_left Cs w1
    have hcA := mul_le_mul_of_nonneg_left cA w2
    nlinarith


end CoreI

theorem interp_core_ineq_aux (α : ℝ) (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((P * S) ^ (2 * α) / (1 + (P * S) ^ (2 * α))) ^ 2 ≤
      (2 - 2 * α) * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (2 * α - 1) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) :=
  CoreI.core0 hα1 hα2 P S hP hS

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((P * S) ^ (2 * α) / (1 + (P * S) ^ (2 * α))) ^ 2 ≤
      (2 - 2 * α) * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (2 * α - 1) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) :=
  interp_core_ineq_aux α hα1 hα2 P S hP hS
