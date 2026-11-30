-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p09
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:43:50.752404+00:00
-- url     : https://prove2.me/submissions/0a2072a8-b85c-43ce-827d-896e22c8f533

import Theorems.hex_93.hex_e6.Thm_HlawkaLower_criticalCornerPowers
import Definitions.hex_3c.hex_b1.Def_HlawkaLowerCornerProjections

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩,
  ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)]⟩,
  ⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩,
  ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)]⟩,
  ⟨![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def box_00000000 : RayRectangle := box_0000000.half false false

private def box_000000000 : RayRectangle := box_00000000.half true false

private def box_0000000000 : RayRectangle := box_000000000.half false false

private def box_00000000000 : RayRectangle := box_0000000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (7796211/8388608:ℚ) (8904062141365,8904062141375) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8320499/8388608:ℚ) (9871619259685,9871619259689) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8456717/8388608:ℚ) (10128991932262,10128991932266) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (30669657/33554432:ℚ) (8672044992733,8672044992744) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (32766809/33554432:ℚ) (9630524397281,9630524397286) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33293479/33554432:ℚ) (9877018059325,9877018059329) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (31718233/33554432:ℚ) (9146650394475,9146650394483) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00000000000 : Fin 3 → ℚ := ![(9821/524288:ℚ), (4645891/16777216:ℚ), (-740103/1048576:ℚ)]

private def mixed_00000000000 : ℚ := (3/2048:ℚ)

private def form_00000000000 : CornerBilinear := cornerBilinearOf 1 shift_00000000000 mixed_00000000000

private theorem check_00000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000000) (cross:=mixed_00000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000000) (ps:=profiles) box_00000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00000000001 : RayRectangle := box_0000000000.half true true

private def box_000000000010 : RayRectangle := box_00000000001.half false false

private def box_0000000000100 : RayRectangle := box_000000000010.half true false

private def pw21 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (30292013/33554432:ℚ) (8503411200831,8503411200843) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33437741/33554432:ℚ) (9944936440714,9944936440717) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33671123/33554432:ℚ) (10055175689384,10055175689387) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (15463625/16777216:ℚ) (8787770733903,8787770733914) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16512201/16777216:ℚ) (9750796578290,9750796578295) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16780087/16777216:ℚ) (10002712401798,10002712401801) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15725769/16777216:ℚ) (9025055216325,9025055216334) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw25,pw3,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (30034449/33554432:ℚ) (8389100592110,8389100592123) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (33180177/33554432:ℚ) (9823796138878,9823796138882) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (33404399/33554432:ℚ) (9929223805581,9929223805585) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (30558737/33554432:ℚ) (8622387865572,8622387865584) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw25,pw21,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw35.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000000100 : Fin 3 → ℚ := ![(2725/131072:ℚ), (2374357/8388608:ℚ), (-366623/524288:ℚ)]

private def mixed_0000000000100 : ℚ := (15/4096:ℚ)

private def form_0000000000100 : CornerBilinear := cornerBilinearOf 1 shift_0000000000100 mixed_0000000000100

private theorem check_0000000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000000100) (cross:=mixed_0000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000000100) (ps:=profiles) box_0000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0000000000101 : RayRectangle := box_000000000010.half true true

private theorem check_0000000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000000101 :=
  adaptiveCornerCheck_omitted (r:=box_0000000000101) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(8438786884725,8438786884738),
    (9535302314482,9535302314493),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000010 :=
  adaptiveCornerCheck_split box_000000000010 true check_0000000000100 check_0000000000101

private def box_000000000011 : RayRectangle := box_00000000001.half false true

private def pw37 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw38 := cornerPower qLo qHi (29143251/33554432:ℚ) (7998000777945,7998000777960) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (33337555/33554432:ℚ) (9897750762610,9897750762614) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33247021/33554432:ℚ) (9855182272262,9855182272266) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29667539/33554432:ℚ) (8227248954093,8227248954107) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw25,pw37,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (14442867/16777216:ℚ) (7886277646066,7886277646081) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (16540019/16777216:ℚ) (9776845749867,9776845749871) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (16490125/16777216:ℚ) (9730142557090,9730142557094) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14967155/16777216:ℚ) (8344811777138,8344811777151) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw37,![pw42,pw43,pw44,pw45]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000000011 : Fin 3 → ℚ := ![(5691/262144:ℚ), (2393971/8388608:ℚ), (-730635/1048576:ℚ)]

private def mixed_000000000011 : ℚ := (19/4096:ℚ)

private def form_000000000011 : CornerBilinear := cornerBilinearOf 1 shift_000000000011 mixed_000000000011

private theorem check_000000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000011) (cross:=mixed_000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000011) (ps:=profiles) box_000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw16] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_00000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000001 :=
  adaptiveCornerCheck_split box_00000000001 false check_000000000010 check_000000000011

private theorem check_0000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000000 :=
  adaptiveCornerCheck_split box_0000000000 true check_00000000000 check_00000000001

private def box_0000000001 : RayRectangle := box_000000000.half false true

private def pw47 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw47,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (28370705/33554432:ℚ) (7664579046908,7664579046925) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32565009/33554432:ℚ) (9536687795416,9536687795422) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32446703/33554432:ℚ) (9481833557833,9481833557839) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (30467857/33554432:ℚ) (8581780820766,8581780820778) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw50,pw51,pw52,pw53]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000001 : Fin 3 → ℚ := ![(2677/131072:ℚ), (1180835/4194304:ℚ), (-1470521/2097152:ℚ)]

private def mixed_0000000001 : ℚ := (207/65536:ℚ)

private def form_0000000001 : CornerBilinear := cornerBilinearOf 1 shift_0000000001 mixed_0000000001

private theorem check_0000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000001) (cross:=mixed_0000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000001) (ps:=profiles) box_0000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw20,pw20] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_split box_000000000 false check_0000000000 check_0000000001

private def box_000000001 : RayRectangle := box_00000000.half true true

private def box_0000000010 : RayRectangle := box_000000001.half false false

private def box_00000000100 : RayRectangle := box_0000000010.half true false

private def box_000000001000 : RayRectangle := box_00000000100.half false false

private theorem check_000000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001000 :=
  adaptiveCornerCheck_omitted (r:=box_000000001000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(7751679607929,7751679607945),
    (9344872755736,9344872755750),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000001001 : RayRectangle := box_00000000100.half false true

private def box_0000000010010 : RayRectangle := box_000000001001.half true false

private theorem check_0000000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010010 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010010) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(8207361466354,8207361466368),
    (9440428223900,9440428223913),
    (9151649036351,9151649036368)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000010011 : RayRectangle := box_000000001001.half true true

private theorem check_0000000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010011 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(7751679607929,7751679607945),
    (9248618931175,9248618931191),
    (8955486226506,8955486226527)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001001 :=
  adaptiveCornerCheck_split box_000000001001 true check_0000000010010 check_0000000010011

private theorem check_00000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000100 :=
  adaptiveCornerCheck_split box_00000000100 false check_000000001000 check_000000001001

private def box_00000000101 : RayRectangle := box_0000000010.half true true

private theorem check_00000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000101 :=
  adaptiveCornerCheck_omitted (r:=box_00000000101) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(6977617654195,6977617654214),
    (9053944576526,9053944576545),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010 :=
  adaptiveCornerCheck_split box_0000000010 true check_00000000100 check_00000000101

private def box_0000000011 : RayRectangle := box_000000001.half false true

private def box_00000000110 : RayRectangle := box_0000000011.half true false

private def pw55 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (27108523/33554432:ℚ) (7131200995492,7131200995511) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33399979/33554432:ℚ) (9927141540145,9927141540149) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32660309/33554432:ℚ) (9580959849530,9580959849536) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (28157099/33554432:ℚ) (7573316582176,7573316582193) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (26593777/33554432:ℚ) (6917776777030,6917776777050) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (32885233/33554432:ℚ) (9685749065054,9685749065059) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32126479/33554432:ℚ) (9333944014129,9333944014137) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (28690929/33554432:ℚ) (7802147923591,7802147923607) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000000110 : Fin 3 → ℚ := ![(13221/524288:ℚ), (4938919/16777216:ℚ), (-359931/524288:ℚ)]

private def mixed_00000000110 : ℚ := (283/32768:ℚ)

private def form_00000000110 : CornerBilinear := cornerBilinearOf 1 shift_00000000110 mixed_00000000110

private theorem check_00000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000110) (cross:=mixed_00000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000110) (ps:=profiles) box_00000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw19,pw19,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00000000111 : RayRectangle := box_0000000011.half true true

private def box_000000001110 : RayRectangle := box_00000000111.half false false

private theorem check_000000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001110 :=
  adaptiveCornerCheck_omitted (r:=box_000000001110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(7305676926959,7305676926977),
    (9151649036351,9151649036368),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000001111 : RayRectangle := box_00000000111.half false true

private def pw65 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (6712787/8388608:ℚ) (7024188888839,7024188888859) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (8285651/8388608:ℚ) (9806170225934,9806170225938) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8098349/8388608:ℚ) (9457155203094,9457155203101) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (7106003/8388608:ℚ) (7687417146103,7687417146119) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw65,pw55,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw71 := cornerPower qLo qHi (25081393/33554432:ℚ) (6304687019282,6304687019304) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (33470001/33554432:ℚ) (9960147902553,9960147902557) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (32065999/33554432:ℚ) (9306108863310,9306108863318) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (26654257/33554432:ℚ) (6942728812917,6942728812937) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw65,pw70,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (24824237/33554432:ℚ) (6202541018707,6202541018730) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33212845/33554432:ℚ) (9839130553744,9839130553748) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31798867/33554432:ℚ) (9183532268028,9183532268036) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (26921389/33554432:ℚ) (7053334625608,7053334625628) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw75,pw76,pw77,pw78]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw79.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001111 : Fin 3 → ℚ := ![(473/16384:ℚ), (5092413/16777216:ℚ), (-22127/32768:ℚ)]

private def mixed_000000001111 : ℚ := (215/16384:ℚ)

private def form_000000001111 : CornerBilinear := cornerBilinearOf 1 shift_000000001111 mixed_000000001111

private theorem check_000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001111) (cross:=mixed_000000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001111) (ps:=profiles) box_000000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw16,pw46] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000111 :=
  adaptiveCornerCheck_split box_00000000111 false check_000000001110 check_000000001111

private theorem check_0000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011 :=
  adaptiveCornerCheck_split box_0000000011 true check_00000000110 check_00000000111

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_split box_000000001 false check_0000000010 check_0000000011

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw80 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw80,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (5948925/8388608:ℚ) (5800188626239,5800188626264) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8046077/8388608:ℚ) (9360587758906,9360587758913) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7682563/8388608:ℚ) (8699216842648,8699216842659) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (6997501/8388608:ℚ) (7502207418507,7502207418524) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw37,pw70,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw79.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12919/524288:ℚ), (2449665/8388608:ℚ), (-724263/1048576:ℚ)]

private def mixed_00000001 : ℚ := (1933/262144:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw19,pw88] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half true false

private def box_000000100 : RayRectangle := box_00000010.half false false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8655380965571,8655380965596),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def box_00000010010 : RayRectangle := box_0000001001.half true false

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_omitted (r:=box_00000010010) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(6548922897766,6548922897788),
    (8856253776909,8856253776931),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010011 : RayRectangle := box_0000001001.half true true

private theorem check_00000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011 :=
  adaptiveCornerCheck_omitted (r:=box_00000010011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8451144436577,8451144436606),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_split box_0000001001 true check_00000010010 check_00000010011

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half false true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half true false

private def box_000000101000 : RayRectangle := box_00000010100.half false false

private def box_0000001010000 : RayRectangle := box_000000101000.half true false

private def pw89 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw90 := cornerPower qLo qHi (11971217/16777216:ℚ) (5856979072988,5856979073012) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16689809/16777216:ℚ) (9917551538810,9917551538813) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (15816047/16777216:ℚ) (9107311089628,9107311089637) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (13019793/16777216:ℚ) (6690684639425,6690684639446) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw89,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (12283545/16777216:ℚ) (6101015667601,6101015667624) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (16477849/16777216:ℚ) (9718664284217,9718664284222) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (15765863/16777216:ℚ) (9061552452088,9061552452097) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (13594265/16777216:ℚ) (7164588070683,7164588070702) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw94,pw70,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (23685429/33554432:ℚ) (5757644997964,5757644997988) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (33122613/33554432:ℚ) (9796796987173,9796796987177) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (31364811/33554432:ℚ) (8985643009168,8985643009178) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (26306869/33554432:ℚ) (6799860556115,6799860556136) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw94,pw89,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw103.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw104.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001010000 : Fin 3 → ℚ := ![(8405/262144:ℚ), (5213841/16777216:ℚ), (-348995/524288:ℚ)]

private def mixed_0000001010000 : ℚ := (71/4096:ℚ)

private def form_0000001010000 : CornerBilinear := cornerBilinearOf 1 shift_0000001010000 mixed_0000001010000

private theorem check_0000001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010000) (cross:=mixed_0000001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010000) (ps:=profiles) box_0000001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw19,pw16,pw64] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0000001010001 : RayRectangle := box_000000101000.half true true

private theorem check_0000001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010001) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(6655154858678,6655154858699),
    (8756226075852,8756226075877),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101000 :=
  adaptiveCornerCheck_split box_000000101000 true check_0000001010000 check_0000001010001

private def box_000000101001 : RayRectangle := box_00000010100.half false true

private def pw105 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw106 := cornerPower qLo qHi (22805885/33554432:ℚ) (5422469209900,5422469209926) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33291645/33554432:ℚ) (9876155720392,9876155720395) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31195779/33554432:ℚ) (8909011249257,8909011249267) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (25427325/33554432:ℚ) (6443064914111,6443064914133) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw94,pw105,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (24309951/33554432:ℚ) (6000113182421,6000113182445) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32698559/33554432:ℚ) (9598750338093,9598750338099) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (31264577/33554432:ℚ) (8940172037362,8940172037372) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (27455679/33554432:ℚ) (7276486159523,7276486159542) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw21,pw70,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (5637265/8388608:ℚ) (5326003848212,5326003848237) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8258705/8388608:ℚ) (9755672408189,9755672408194) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (7732079/8388608:ℚ) (8788250818738,8788250818749) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6423697/8388608:ℚ) (6550812282895,6550812282917) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw21,pw105,![pw114,pw115,pw116,pw117]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw36.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw118.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000000101001 : Fin 3 → ℚ := ![(8773/262144:ℚ), (5260957/16777216:ℚ), (-694103/1048576:ℚ)]

private def mixed_000000101001 : ℚ := (157/8192:ℚ)

private def form_000000101001 : CornerBilinear := cornerBilinearOf 1 shift_000000101001 mixed_000000101001

private theorem check_000000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101001) (cross:=mixed_000000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101001) (ps:=profiles) box_000000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw19,pw16,pw119] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_split box_00000010100 false check_000000101000 check_000000101001

private def box_00000010101 : RayRectangle := box_0000001010.half true true

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_omitted (r:=box_00000010101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(6130344405266,6130344405289),
    (8655380965571,8655380965596),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 true check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def pw120 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw121 := cornerPower qLo qHi (5199287/8388608:ℚ) (4685222360203,4685222360230) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8345015/8388608:ℚ) (9917759683840,9917759683844) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (7645769/8388608:ℚ) (8633275036042,8633275036054) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (5985719/8388608:ℚ) (5857150448584,5857150448608) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw21,pw120,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (20284411/33554432:ℚ) (4503467419730,4503467419757) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32867323/33554432:ℚ) (9677389615579,9677389615584) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30047237/33554432:ℚ) (8394762612501,8394762612514) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (24478715/33554432:ℚ) (6066266897764,6066266897788) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw37,pw120,![pw125,pw126,pw127,pw128]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw129.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011 : Fin 3 → ℚ := ![(19121/524288:ℚ), (2680253/8388608:ℚ), (-1371745/2097152:ℚ)]

private def mixed_0000001011 : ℚ := (757/32768:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw19,pw18,pw119] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 false check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half true true

private def box_000000110 : RayRectangle := box_00000011.half false false

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_omitted (r:=box_000000110) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000111 : RayRectangle := box_00000011.half false true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private theorem check_0000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110 :=
  adaptiveCornerCheck_omitted (r:=box_0000001110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4937128221282,4937128221309),
    (8243344026051,8243344026083),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001111 : RayRectangle := box_000000111.half false true

private def box_00000011110 : RayRectangle := box_0000001111.half true false

private def box_000000111100 : RayRectangle := box_00000011110.half false false

private theorem check_000000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111100 :=
  adaptiveCornerCheck_omitted (r:=box_000000111100) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(5621617296675,5621617296700),
    (8347703019937,8347703019968),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000111101 : RayRectangle := box_00000011110.half false true

private theorem check_000000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111101 :=
  adaptiveCornerCheck_omitted (r:=box_000000111101) (main:=1) ![⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(5823155146076,5823155146100),
    (8451144436577,8451144436606),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011110 :=
  adaptiveCornerCheck_split box_00000011110 false check_000000111100 check_000000111101

private def box_00000011111 : RayRectangle := box_0000001111.half true true

private theorem check_00000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011111 :=
  adaptiveCornerCheck_omitted (r:=box_00000011111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4937128221282,4937128221309),
    (8031758343689,8031758343724),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_split box_0000001111 true check_00000011110 check_00000011111

private theorem check_000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_split box_000000111 false check_0000001110 check_0000001111

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 false check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 true check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def box_0000010 : RayRectangle := box_000001.half true false

private def pw130 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw130,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (5434773/8388608:ℚ) (5025984102009,5025984102035) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7531925/8388608:ℚ) (8430420776935,8430420776947) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (7148139/8388608:ℚ) (7759790598559,7759790598575) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw70,pw70,![pw133,pw134,pw135,pw134]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw79.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(53543/2097152:ℚ), (4912399/16777216:ℚ), (-2893783/4194304:ℚ)]

private def mixed_0000010 : ℚ := (4333/524288:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw16,pw136] (by decide +kernel) (gx:=gap18Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def box_00000110 : RayRectangle := box_0000011.half false false

private def box_000001100 : RayRectangle := box_00000110.half true false

private def pw137 := cornerPower qLo qHi (1422957/2097152:ℚ) (5407940146192,5407940146217) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1947245/2097152:ℚ) (8890976226045,8890976226055) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1853843/2097152:ℚ) (8224589494768,8224589494782) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1816173/2097152:ℚ) (7961284112303,7961284112318) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw55,pw70,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1203703/2097152:ℚ) (4148095957564,4148095957592) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1990135/2097152:ℚ) (9203357015008,9203357015016) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1810953/2097152:ℚ) (7925047297457,7925047297472) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1596919/2097152:ℚ) (6492686148602,6492686148624) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw55,pw120,![pw141,pw142,pw143,pw144]⟩

private def shift_000001100 : Fin 3 → ℚ := ![(19769/524288:ℚ), (2689325/8388608:ℚ), (-1368987/2097152:ℚ)]

private def mixed_000001100 : ℚ := (3225/131072:ℚ)

private def form_000001100 : CornerBilinear := cornerBilinearOf 1 shift_000001100 mixed_000001100

private theorem check_000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001100) (cross:=mixed_000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001100) (ps:=profiles) box_000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw19,pw18,pw46] (by decide +kernel) (gx:=gap8Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_000001101 : RayRectangle := box_00000110.half true true

private def box_0000011010 : RayRectangle := box_000001101.half false false

private def box_00000110100 : RayRectangle := box_0000011010.half true false

private def pw145 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw146 := cornerPower qLo qHi (18543527/33554432:ℚ) (3906438041073,3906438041101) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33223591/33554432:ℚ) (9844176673658,9844176673662) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (29690969/33554432:ℚ) (8237549605532,8237549605546) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (22737831/33554432:ℚ) (5396845415139,5396845415165) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw37,pw145,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (154467/262144:ℚ) (4324415754201,4324415754229) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (252771/262144:ℚ) (9439250302085,9439250302092) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (230557/262144:ℚ) (8158680760042,8158680760056) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (195427/262144:ℚ) (6278118991958,6278118991981) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw150,pw120,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (18032079/33554432:ℚ) (3737051911760,3737051911788) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32712143/33554432:ℚ) (9605071334003,9605071334009) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (29153841/33554432:ℚ) (8002607633012,8002607633027) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (23274959/33554432:ℚ) (5600300417215,5600300417240) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw150,pw145,![pw155,pw156,pw157,pw158]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw119.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw159.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000110100 : Fin 3 → ℚ := ![(23523/524288:ℚ), (5631367/16777216:ℚ), (-5149/8192:ℚ)]

private def mixed_00000110100 : ℚ := (1187/32768:ℚ)

private def form_00000110100 : CornerBilinear := cornerBilinearOf 1 shift_00000110100 mixed_00000110100

private theorem check_00000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000110100) (cross:=mixed_00000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000110100) (ps:=profiles) box_00000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw19,pw36,pw79] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00000110101 : RayRectangle := box_0000011010.half true true

private theorem check_00000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110101 :=
  adaptiveCornerCheck_omitted (r:=box_00000110101) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011010 :=
  adaptiveCornerCheck_split box_0000011010 true check_00000110100 check_00000110101

private def box_0000011011 : RayRectangle := box_000001101.half false true

private def pw160 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw161 := cornerPower qLo qHi (16304039/33554432:ℚ) (3185562108474,3185562108501) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (33081255/33554432:ℚ) (9777415844571,9777415844575) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (28784729/33554432:ℚ) (7842615415901,7842615415917) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (21546919/33554432:ℚ) (4955747198586,4955747198612) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw150,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (7897183/16777216:ℚ) (3029177181016,3029177181043) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16285791/16777216:ℚ) (9539738882643,9539738882649) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14122913/16777216:ℚ) (7611175910258,7611175910275) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (11042911/16777216:ℚ) (5153630026312,5153630026338) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw55,pw160,![pw165,pw166,pw167,pw168]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw64.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw169.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000011011 : Fin 3 → ℚ := ![(26035/524288:ℚ), (1439369/4194304:ℚ), (-323375/524288:ℚ)]

private def mixed_0000011011 : ℚ := (2855/65536:ℚ)

private def form_0000011011 : CornerBilinear := cornerBilinearOf 1 shift_0000011011 mixed_0000011011

private theorem check_0000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011011) (cross:=mixed_0000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011011) (ps:=profiles) box_0000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw19,pw36,pw171] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001101 :=
  adaptiveCornerCheck_split box_000001101 false check_0000011010 check_0000011011

private theorem check_00000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110 :=
  adaptiveCornerCheck_split box_00000110 true check_000001100 check_000001101

private def box_00000111 : RayRectangle := box_0000011.half false true

private def pw172 := cornerPower qLo qHi (7387907/16777216:ℚ) (2725453473743,2725453473770) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (15776515/16777216:ℚ) (9071258016910,9071258016919) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (13583613/16777216:ℚ) (7155692248562,7155692248581) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (11582211/16777216:ℚ) (5558204013786,5558204013811) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw70,pw160,![pw172,pw173,pw174,pw175]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw169.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000111 : Fin 3 → ℚ := ![(3085/65536:ℚ), (2817941/8388608:ℚ), (-1326479/2097152:ℚ)]

private def mixed_00000111 : ℚ := (2417/65536:ℚ)

private def form_00000111 : CornerBilinear := cornerBilinearOf 1 shift_00000111 mixed_00000111

private theorem check_00000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000111) (cross:=mixed_00000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000111) (ps:=profiles) box_00000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt34 pt27 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw19,pw36,pw36] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_split box_0000011 false check_00000110 check_00000111

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw176 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw176,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (10715733/33554432:ℚ) (1637908728374,1637908728397) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (27492949/33554432:ℚ) (7292147908734,7292147908753) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (22838699/33554432:ℚ) (5434840386905,5434840386931) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw179,pw180,pw181,pw180]⟩

private def pw182 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw169.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(386697/2097152:ℚ), (7212937/16777216:ℚ), (-1885621/4194304:ℚ)]

private def mixed_00001 : ℚ := (639171/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw16,pw36,pw183] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001 : RayRectangle := box_0001000.half true true

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def box_000100100 : RayRectangle := box_00010010.half false false

private def box_0001001000 : RayRectangle := box_000100100.half false false

private theorem check_0001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001000 :=
  adaptiveCornerCheck_omitted (r:=box_0001001000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(4195786660534,4195786660562),
    (7816141442623,7816141442661),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001001001 : RayRectangle := box_000100100.half false true

private def box_00010010010 : RayRectangle := box_0001001001.half true false

private theorem check_00010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010010 :=
  adaptiveCornerCheck_omitted (r:=box_00010010010) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(4937128221282,4937128221309),
    (8031758343689,8031758343724),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010010011 : RayRectangle := box_0001001001.half true true

private theorem check_00010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010011 :=
  adaptiveCornerCheck_omitted (r:=box_00010010011) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001001 :=
  adaptiveCornerCheck_split box_0001001001 true check_00010010010 check_00010010011

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_split box_000100100 false check_0001001000 check_0001001001

private def box_000100101 : RayRectangle := box_00010010.half false true

private def pw184 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw185 := cornerPower qLo qHi (12384309/33554432:ℚ) (2060176481118,2060176481143) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33355829/33554432:ℚ) (9906351288298,9906351288302) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27461579/33554432:ℚ) (7278964653208,7278964653227) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (18675765/33554432:ℚ) (3950683413949,3950683413977) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw55,pw184,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (5688053/16777216:ℚ) (1800752145903,1800752145927) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16173813/16777216:ℚ) (9435985030837,9435985030844) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (13186315/16777216:ℚ) (6826821528209,6826821528230) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (9882357/16777216:ℚ) (4321967913848,4321967913876) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw70,pw184,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw193.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw193 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100101 : Fin 3 → ℚ := ![(17855/262144:ℚ), (3114163/8388608:ℚ), (-4603/8192:ℚ)]

private def mixed_000100101 : ℚ := (10349/131072:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw19,pw119,pw104] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 false check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half true true

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_omitted (r:=box_00010011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

private def pw194 := cornerPower qLo qHi (6371243/16777216:ℚ) (2155410736343,2155410736368) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (14759851/16777216:ℚ) (8162364391841,8162364391855) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (12503125/16777216:ℚ) (6274775496821,6274775496844) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (12662699/16777216:ℚ) (6402177437853,6402177437875) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw120,pw160,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (2341951/8388608:ℚ) (1323588870001,1323588870022) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (7584831/8388608:ℚ) (8524470526748,8524470526760) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6046657/8388608:ℚ) (5951941355299,5951941355323) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5487679/8388608:ℚ) (5103751352056,5103751352082) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw120,pw184,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010100 : Fin 3 → ℚ := ![(20491/262144:ℚ), (3177427/8388608:ℚ), (-72025/131072:ℚ)]

private def mixed_00010100 : ℚ := (12513/131072:ℚ)

private def form_00010100 : CornerBilinear := cornerBilinearOf 1 shift_00010100 mixed_00010100

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100) (cross:=mixed_00010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100) (ps:=profiles) box_00010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw202,pw16,pw64,pw171] (by decide +kernel) (gx:=gap17Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_00010101 : RayRectangle := box_0001010.half true true

private def pw203 := cornerPower qLo qHi (251787/1048576:ℚ) (1042341805552,1042341805571) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1038219/1048576:ℚ) (9843902883303,9843902883307) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (796789/1048576:ℚ) (6471169675795,6471169675817) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (513931/1048576:ℚ) (3229571339602,3229571339630) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw70,pw182,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (6093957/33554432:ℚ) (669544935117,669544935132) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (31259781/33554432:ℚ) (8937998475533,8937998475543) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (23266171/33554432:ℚ) (5596949347414,5596949347439) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (18676869/33554432:ℚ) (3951053573877,3951053573905) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw120,pw182,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw211.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw211 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00010101 : Fin 3 → ℚ := ![(224075/2097152:ℚ), (3479047/8388608:ℚ), (-118915/262144:ℚ)]

private def mixed_00010101 : ℚ := (45075/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw19,pw64,pw213] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 true check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half false true

private def pw214 := cornerPower qLo qHi (4166067/33554432:ℚ) (366426187102,366426187113) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (29331891/33554432:ℚ) (8080209314156,8080209314171) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (20999757/33554432:ℚ) (4757772492676,4757772492703) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (20943283/33554432:ℚ) (4737508963686,4737508963713) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw160,pw182,![pw214,pw215,pw216,pw217]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw211.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw211 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw218 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0001011 : Fin 3 → ℚ := ![(268125/2097152:ℚ), (7077509/16777216:ℚ), (-979955/2097152:ℚ)]

private def mixed_0001011 : ℚ := (98863/524288:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 1 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw218,pw18,pw79,pw119] (by decide +kernel) (gx:=gap22Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half false false

private theorem check_00011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_omitted (r:=box_00011010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011011 : RayRectangle := box_0001101.half false true

private theorem check_00011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_omitted (r:=box_00011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 false check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def box_000111000 : RayRectangle := box_00011100.half false false

private theorem check_000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111000 :=
  adaptiveCornerCheck_omitted (r:=box_000111000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111001 : RayRectangle := box_00011100.half false true

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_omitted (r:=box_000111001) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw219 := cornerPower qLo qHi (2989877/33554432:ℚ) (216588959816,216588959824) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (32350005/33554432:ℚ) (9437084967316,9437084967322) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (22175947/33554432:ℚ) (5187001983490,5187001983516) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15572789/33554432:ℚ) (2962099659966,2962099659993) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw120,pw87,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (153803/4194304:ℚ) (53024564135,53024564140) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3823819/4194304:ℚ) (8636620171783,8636620171794) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2467637/4194304:ℚ) (4313785126312,4313785126339) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (2250955/4194304:ℚ) (3729027493996,3729027494024) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw160,pw87,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw227.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(63267/262144:ℚ), (8707933/16777216:ℚ), (-164743/2097152:ℚ)]

private def mixed_00011101 : ℚ := (168437/262144:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw16,pw104,pw129] (by decide +kernel) (gx:=gap22Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 false check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_omitted (r:=box_00011110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_omitted (r:=box_000111110) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111111 : RayRectangle := box_00011111.half true true

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_omitted (r:=box_000111111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 true check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def pw229 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw230 := cornerPower qLo qHi (34479/262144:ℚ) (401486917559,401486917571) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (296623/262144:ℚ) (12163452282446,12163452282465) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (227665/262144:ℚ) (7997073870014,7997073870029) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw229,![pw230,pw231,pw232,pw230]⟩

private def pw233 := cornerPower qLo qHi (414041/33554432:ℚ) (9435647430,9435647433) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (41528999/33554432:ℚ) (14020710382213,14020710382248) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (25579865/33554432:ℚ) (6504434795942,6504434795964) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw182,![pw233,pw234,pw235,pw233]⟩

private def pw236 := cornerPower qLo qHi (1021339/33554432:ℚ) (39470952707,39470952711) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (34575771/33554432:ℚ) (10486712276666,10486712276673) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (24144485/33554432:ℚ) (5935512537158,5935512537181) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (9409947/33554432:ℚ) (1333038840650,1333038840671) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw70,pw229,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (237073/2097152:ℚ) (315820428146,315820428156) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2384367/2097152:ℚ) (12256059803992,12256059804012) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1285649/2097152:ℚ) (4604511830232,4604511830259) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (287215/2097152:ℚ) (428062568720,428062568732) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw70,pw182,![pw240,pw241,pw242,pw243]⟩

private def gap29Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw245 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001000 : Fin 3 → ℚ := ![(802331/4194304:ℚ), (1905659/4194304:ℚ), (-581665/4194304:ℚ)]

private def mixed_001000 : ℚ := (6423/524288:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 1 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw183,pw46,pw245] (by decide +kernel) (gx:=gap11Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half true true

private def pw246 := cornerPower qLo qHi (6118487/33554432:ℚ) (673821623473,673821623488) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (44213161/33554432:ℚ) (15483928634201,15483928634250) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (22895703/33554432:ℚ) (5456356141039,5456356141064) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw160,![pw246,pw247,pw248,pw246]⟩

private def pw249 := cornerPower qLo qHi (2572243/8388608:ℚ) (1535731420615,1535731420638) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (10010669/8388608:ℚ) (13233741448709,13233741448737) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (4669395/8388608:ℚ) (3951291971694,3951291971722) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (475091/8388608:ℚ) (105606220400,105606220406) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw70,pw160,![pw249,pw250,pw251,pw252]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw211.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw211 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw253 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw254 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(1606535/4194304:ℚ), (11716545/16777216:ℚ), (-2337787/2097152:ℚ)]

private def mixed_001001 : ℚ := (-395679/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw253,pw254,pw171,pw228] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_omitted (r:=box_001010) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def pw255 := cornerPower qLo qHi (19659607/33554432:ℚ) (4285596087044,4285596087071) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (47449257/33554432:ℚ) (17318265913195,17318265913262) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw255,pw256,pw255,pw255]⟩

private def pw257 := cornerPower qLo qHi (14744705/33554432:ℚ) (2716364291634,2716364291661) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (35586943/33554432:ℚ) (10976937619016,10976937619026) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2032511/33554432:ℚ) (117480081529,117480081536) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw257,pw258,pw257,pw259]⟩

private def pw260 := cornerPower qLo qHi (29193205/33554432:ℚ) (8019740316845,8019740316860) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (37915659/33554432:ℚ) (12137016059725,12137016059744) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (12415989/33554432:ℚ) (2068535619368,2068535619393) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw260,pw261,pw262,pw262]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw169.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0011 : Fin 3 → ℚ := ![(334885/4194304:ℚ), (8762173/16777216:ℚ), (-870909/1048576:ℚ)]

private def mixed_0011 : ℚ := (-226845/1048576:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw263,pw118,pw170] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw264 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw182,pw0,![pw264,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (3124455/16777216:ℚ) (696728477439,696728477455) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (11513063/16777216:ℚ) (5505701272097,5505701272122) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (9458457/16777216:ℚ) (4031841624436,4031841624464) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (15707367/16777216:ℚ) (9008322235854,9008322235863) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw182,pw160,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-156881/1048576:ℚ), (4411101/16777216:ℚ), (-2879797/4194304:ℚ)]

private def mixed_01000 : ℚ := (-355005/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw119,pw171,pw271] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw272 := cornerPower qLo qHi (298777/16777216:ℚ) (16877566088,16877566092) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (12881689/16777216:ℚ) (6578549873238,6578549873259) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (8089831/16777216:ℚ) (3147131361829,3147131361856) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw182,pw182,![pw272,pw273,pw274,pw273]⟩

private def shift_010010 : Fin 3 → ℚ := ![(1524101/4194304:ℚ), (9053211/16777216:ℚ), (-279371/2097152:ℚ)]

private def mixed_010010 : ℚ := (449155/524288:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw46,pw118,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def box_0100110 : RayRectangle := box_010011.half false false

private def pw275 := cornerPower qLo qHi (826823/33554432:ℚ) (28238760073,28238760077) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (32727609/33554432:ℚ) (9612269943966,9612269943972) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (17604039/33554432:ℚ) (3597430870940,3597430870968) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (15950393/33554432:ℚ) (3076742731903,3076742731930) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw160,pw229,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (287821/4194304:ℚ) (143164984390,143164984397) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (3433549/4194304:ℚ) (7281827070832,7281827070850) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2333619/4194304:ℚ) (3948399367847,3948399367874) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2909261/4194304:ℚ) (5599968251508,5599968251533) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw184,pw182,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (1319103/16777216:ℚ) (177624199187,177624199195) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (15458113/16777216:ℚ) (8782806521821,8782806521832) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (7610559/16777216:ℚ) (2856781873837,2856781873864) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (9166657/16777216:ℚ) (3836482432892,3836482432920) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw184,pw229,![pw283,pw284,pw285,pw286]⟩

private def gap32Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0100110 : Fin 3 → ℚ := ![(285769/2097152:ℚ), (8704861/16777216:ℚ), (-295061/2097152:ℚ)]

private def mixed_0100110 : ℚ := (13029/131072:ℚ)

private def form_0100110 : CornerBilinear := cornerBilinearOf 1 shift_0100110 mixed_0100110

private theorem check_0100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100110) (cross:=mixed_0100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100110) (ps:=profiles) box_0100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw19,pw213,pw104] (by decide +kernel) (gx:=gap25Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0100111 : RayRectangle := box_010011.half false true

private def pw287 := cornerPower qLo qHi (4686239/33554432:ℚ) (441545241543,441545241555) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (28868193/33554432:ℚ) (7878688640931,7878688640947) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (13074847/33554432:ℚ) (2245193655744,2245193655769) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (20479585/33554432:ℚ) (4572339697051,4572339697078) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw182,pw229,![pw287,pw288,pw289,pw290]⟩

private def shift_0100111 : Fin 3 → ℚ := ![(49119/2097152:ℚ), (7994911/16777216:ℚ), (-1775527/4194304:ℚ)]

private def mixed_0100111 : ℚ := (-343019/524288:ℚ)

private def form_0100111 : CornerBilinear := cornerBilinearOf 1 shift_0100111 mixed_0100111

private theorem check_0100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100111) (cross:=mixed_0100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100111) (ps:=profiles) box_0100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw18,pw159,pw171] (by decide +kernel) (gx:=gap26Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_split box_010011 false check_0100110 check_0100111

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw291 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw229,pw0,![pw291,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (4593851/16777216:ℚ) (1283483985392,1283483985413) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (12183365/16777216:ℚ) (6022340065841,6022340065864) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw229,pw229,![pw294,pw295,pw294,pw295]⟩

private def gap33Cap : ℚ := 4*(pw160.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw160 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw296 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-307159/4194304:ℚ), (3794757/8388608:ℚ), (-8352773/16777216:ℚ)]

private def mixed_0101 : ℚ := (-401643/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw46,pw213,pw296] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half false false

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_omitted (r:=box_01100000) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100001 : RayRectangle := box_0110000.half false true

private def pw297 := cornerPower qLo qHi (5808043/33554432:ℚ) (620443523080,620443523094) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (31940693/33554432:ℚ) (9248536072149,9248536072157) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (14196651/33554432:ℚ) (2558085708215,2558085708242) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (15163477/33554432:ℚ) (2839654156653,2839654156680) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw184,pw87,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (8022455/33554432:ℚ) (1035229834787,1035229834806) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (29726281/33554432:ℚ) (8253082986661,8253082986675) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (12216759/33554432:ℚ) (2016174635445,2016174635470) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (17143369/33554432:ℚ) (3449370088776,3449370088804) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw182,pw87,![pw301,pw302,pw303,pw304]⟩

private def gap34Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100001 : Fin 3 → ℚ := ![(49119/2097152:ℚ), (7994911/16777216:ℚ), (-785911/1048576:ℚ)]

private def mixed_01100001 : ℚ := (-166379/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw211,pw16,pw202,pw129] (by decide +kernel) (gx:=gap26Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 false check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def pw305 := cornerPower qLo qHi (11484627/33554432:ℚ) (1828054590438,1828054590462) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (30458413/33554432:ℚ) (8577565107121,8577565107133) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (13681197/33554432:ℚ) (2412446691714,2412446691740) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw182,pw182,![pw305,pw306,pw305,pw307]⟩

private def pw308 := cornerPower qLo qHi (859993/4194304:ℚ) (811492105459,811492105476) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (3334311/4194304:ℚ) (6951082849142,6951082849162) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1384281/4194304:ℚ) (1725609621636,1725609621659) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2810023/4194304:ℚ) (5300242320517,5300242320543) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw87,pw229,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (13832769/33554432:ℚ) (2454945275141,2454945275168) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (28110271/33554432:ℚ) (7553363432819,7553363432836) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (9638465/33554432:ℚ) (1384711241923,1384711241945) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (15527359/33554432:ℚ) (2948415311422,2948415311450) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw87,pw182,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0111000 : Fin 3 → ℚ := ![(-96553/2097152:ℚ), (7703567/16777216:ℚ), (-1456479/2097152:ℚ)]

private def mixed_0111000 : ℚ := (-154437/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw316,pw18,pw218,pw118] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private def pw317 := cornerPower qLo qHi (21016431/33554432:ℚ) (4763761419755,4763761419781) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (29315217/33554432:ℚ) (8072930357753,8072930357768) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8433519/33554432:ℚ) (1120554292457,1120554292476) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (8343697/33554432:ℚ) (1101697457539,1101697457558) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw87,pw160,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (23574741/33554432:ℚ) (5715056849547,5715056849572) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (26756907/33554432:ℚ) (6985154630240,6985154630260) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (6797525/33554432:ℚ) (796138201152,796138201168) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (9979691/33554432:ℚ) (1463210351582,1463210351604) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw229,pw160,![pw321,pw322,pw323,pw324]⟩

private def gap35Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-105303/1048576:ℚ), (3794757/8388608:ℚ), (-5998431/8388608:ℚ)]

private def mixed_011101 : ℚ := (-31319/131072:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt64 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw46,pw212,pw79] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw325 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw325,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (19565549/33554432:ℚ) (4253144003330,4253144003357) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (13988883/33554432:ℚ) (2499003044836,2499003044862) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (2788333/33554432:ℚ) (193909099042,193909099050) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (30766099/33554432:ℚ) (8715306024707,8715306024718) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw160,pw229,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw333 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-1989239/8388608:ℚ), (3794757/8388608:ℚ), (-8352773/16777216:ℚ)]

private def mixed_100 : ℚ := (-278779/1048576:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw79,pw332,pw333] (by decide +kernel) (gx:=gap36Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw334 := cornerPower qLo qHi (894929/2097152:ℚ) (2593076711893,2593076711919) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (1202223/2097152:ℚ) (4140015165643,4140015165671) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (370641/2097152:ℚ) (641262806746,641262806761) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1726511/2097152:ℚ) (7347391487859,7347391487877) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw182,pw229,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (28954553/33554432:ℚ) (7916077794422,7916077794437) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (21377095/33554432:ℚ) (4893982741771,4893982741798) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (3788729/33554432:ℚ) (315234838247,315234838258) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (12988487/33554432:ℚ) (2221734723462,2221734723488) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw182,pw160,![pw338,pw339,pw340,pw341]⟩

private def shift_10100 : Fin 3 → ℚ := ![(-468429/2097152:ℚ), (3794757/8388608:ℚ), (-5998431/8388608:ℚ)]

private def mixed_10100 : ℚ := (-124325/1048576:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 1 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw64,pw245,pw119] (by decide +kernel) (gx:=gap29Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private theorem check_10101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_omitted (r:=box_10101) (main:=1) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (8451144436577,8451144436606),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def pw342 := cornerPower qLo qHi (44393077/33554432:ℚ) (15583913592347,15583913592396) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (22715787/33554432:ℚ) (5388554983221,5388554983247) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2450037/33554432:ℚ) (157967477022,157967477030) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw182,pw0,![pw342,pw343,pw344,pw344]⟩

private def pw345 := cornerPower qLo qHi (50787657/33554432:ℚ) (19288852120896,19288852120984) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (16321207/33554432:ℚ) (3190880291523,3190880291551) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (456009/33554432:ℚ) (10995862133,10995862137) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw345,pw346,pw347,pw347]⟩

private def gap37Cap : ℚ := 4*(pw160.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw160 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw348 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(-1052381/4194304:ℚ), (7705037/16777216:ℚ), (-6074551/8388608:ℚ)]

private def mixed_1011 : ℚ := (-1147895/4194304:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 1 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw118,pw228,pw18] (by decide +kernel) (gx:=gap30Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw349 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw350 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw349,pw349,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (3974907/2097152:ℚ) (27551130986231,27551130986421) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (219397/2097152:ℚ) (279321260999,279321261009) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw351,pw352,pw352,pw352]⟩

private def gap38Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw353 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw354 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-963579/4194304:ℚ), (11192979/33554432:ℚ), (-20037719/33554432:ℚ)]

private def mixed_11 : ℚ := (-2495089/8388608:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw353,pw169,pw245,pw354] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox11001011Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (30972173/33554432:ℚ) (8808010690888,8808010690898) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36136691/33554432:ℚ) (11246914667790,11246914667802) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (15824247/33554432:ℚ) (3038265358098,3038265358125) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32601463/33554432:ℚ) (9553613731269,9553613731275) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34507401/33554432:ℚ) (10453864896686,10453864896692) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (13278407/16777216:ℚ) (6902543403035,6902543403055) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16081721/16777216:ℚ) (9350970866208,9350970866216) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (17472711/16777216:ℚ) (10664963389861,10664963389869) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11598669/33554432:ℚ) (1856909111316,1856909111340) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (28375885/33554432:ℚ) (7666797192875,7666797192892) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (30344371/33554432:ℚ) (8526718209119,8526718209131) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (19987277/33554432:ℚ) (4399358610804,4399358610831) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000 : Fin 3 → ℚ := ![(158507/4194304:ℚ), (1310349/16777216:ℚ), (-3000097/4194304:ℚ)]

private def mixed_00000 : ℚ := (189781/2097152:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 1 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half false true

private def pw23 := cornerPower qLo qHi (11333075/16777216:ℚ) (5369904447419,5369904447444) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13832749/16777216:ℚ) (7364818948138,7364818948156) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (19721683/16777216:ℚ) (12921190519338,12921190519363) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (7764595/33554432:ℚ) (982988796601,982988796620) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (24541811/33554432:ℚ) (6091068565799,6091068565822) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (25789837/33554432:ℚ) (6589261370925,6589261370947) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw27]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(104205/1048576:ℚ), (260661/2097152:ℚ), (-6399767/8388608:ℚ)]

private def mixed_00001 : ℚ := (28295/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def pw33 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower qLo qHi (6059619/16777216:ℚ) (1990725502058,1990725502083) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16545379/16777216:ℚ) (9781867876972,9781867876976) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (17009053/16777216:ℚ) (10219902544958,10219902544963) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw34,pw35,pw36,pw34]⟩

private def pw37 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw38 := cornerPower qLo qHi (14864119/33554432:ℚ) (2751314722137,2751314722164) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (31641335/33554432:ℚ) (9111528416821,9111528416830) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33370377/33554432:ℚ) (9913200169974,9913200169977) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16961271/33554432:ℚ) (3391478636562,3391478636589) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (697893/2097152:ℚ) (1748396095878,1748396095902) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2008613/2097152:ℚ) (9339161453586,9339161453593) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2054619/2097152:ℚ) (9680460971931,9680460971936) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (828965/2097152:ℚ) (2296738646769,2296738646795) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw37,pw33,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw19.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw48.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100000 : Fin 3 → ℚ := ![(14645/131072:ℚ), (2878771/16777216:ℚ), (-1493009/2097152:ℚ)]

private def mixed_000100000 : ℚ := (3589/65536:ℚ)

private def form_000100000 : CornerBilinear := cornerBilinearOf 1 shift_000100000 mixed_000100000

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000) (cross:=mixed_000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000) (ps:=profiles) box_000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw49,pw50] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def pw51 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw52 := cornerPower qLo qHi (5143489/16777216:ℚ) (1535259723944,1535259723966) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (16677825/16777216:ℚ) (9906267029875,9906267029879) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (16876607/16777216:ℚ) (10094058358541,10094058358545) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw51,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (727661/2097152:ℚ) (1868062724513,1868062724537) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2038381/2097152:ℚ) (9559481936468,9559481936474) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (2090387/2097152:ℚ) (9948920486096,9948920486100) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (793197/2097152:ℚ) (2141664377849,2141664377874) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw55,pw33,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (2453247/8388608:ℚ) (1424660731727,1424660731749) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8220415/8388608:ℚ) (9684081163182,9684081163187) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8294657/8388608:ℚ) (9823069254857,9823069254861) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2715391/8388608:ℚ) (1673378522204,1673378522227) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw55,pw51,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw31.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw65.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010000100 : Fin 3 → ℚ := ![(31829/262144:ℚ), (1581367/8388608:ℚ), (-174545/262144:ℚ)]

private def mixed_00010000100 : ℚ := (167/2048:ℚ)

private def form_00010000100 : CornerBilinear := cornerBilinearOf 1 shift_00010000100 mixed_00010000100

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000100) (cross:=mixed_00010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000100) (ps:=profiles) box_00010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw20,pw49,pw66] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000101) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def pw67 := cornerPower qLo qHi (4000991/16777216:ℚ) (1031045700886,1031045700905) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16583903/16777216:ℚ) (9817991474999,9817991475004) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16446241/16777216:ℚ) (9689133275640,9689133275645) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (4525279/16777216:ℚ) (1253251406710,1253251406731) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw55,pw17,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (3766267/16777216:ℚ) (936833465551,936833465569) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16349179/16777216:ℚ) (9598656818987,9598656818992) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16156677/16777216:ℚ) (9420144539421,9420144539428) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (4814843/16777216:ℚ) (1382712762608,1382712762629) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw37,pw17,![pw71,pw72,pw73,pw74]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw19.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw75.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000011 : Fin 3 → ℚ := ![(8565/65536:ℚ), (1684601/8388608:ℚ), (-665701/1048576:ℚ)]

private def mixed_0001000011 : ℚ := (855/8192:ℚ)

private def form_0001000011 : CornerBilinear := cornerBilinearOf 1 shift_0001000011 mixed_0001000011

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011) (cross:=mixed_0001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011) (ps:=profiles) box_0001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw20,pw20,pw66] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def pw76 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw77 := cornerPower qLo qHi (13904717/33554432:ℚ) (2475214172049,2475214172075) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (30681933/33554432:ℚ) (8677547229972,8677547229983) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32232627/33554432:ℚ) (9382871417378,9382871417385) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (18099021/33554432:ℚ) (3759064548410,3759064548438) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw76,pw3,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (3298309/16777216:ℚ) (759166838308,759166838324) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (15881221/16777216:ℚ) (9166864743146,9166864743155) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15576059/16777216:ℚ) (8889256637784,8889256637794) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (5395461/16777216:ℚ) (1656161575664,1656161575687) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw75.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010001 : Fin 3 → ℚ := ![(68073/524288:ℚ), (3291715/16777216:ℚ), (-2784991/4194304:ℚ)]

private def mixed_00010001 : ℚ := (11743/131072:ℚ)

private def form_00010001 : CornerBilinear := cornerBilinearOf 1 shift_00010001 mixed_00010001

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001) (cross:=mixed_00010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001) (ps:=profiles) box_00010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw20,pw20,pw86] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw87 := cornerPower qLo qHi (556967/4194304:ℚ) (407621077341,407621077353) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3702695/4194304:ℚ) (8207048800015,8207048800029) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3637337/4194304:ℚ) (7978629217588,7978629217603) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1605543/4194304:ℚ) (2182782518701,2182782518727) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw87,pw88,pw89,pw90]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(30359/524288:ℚ), (2235723/16777216:ℚ), (-1957633/4194304:ℚ)]

private def mixed_0001001 : ℚ := (82583/262144:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt3 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw31,pw31,pw92] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private def box_00010100000 : RayRectangle := box_0001010000.half false false

private theorem check_00010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100000 :=
  adaptiveCornerCheck_omitted (r:=box_00010100000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100001 : RayRectangle := box_0001010000.half false true

private def pw93 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower qLo qHi (6215005/33554432:ℚ) (690746403575,690746403591) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33477981/33554432:ℚ) (9963912011874,9963912011877) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (32582307/33554432:ℚ) (9544718038821,9544718038827) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7263581/33554432:ℚ) (884372717540,884372717557) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw93,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (2875669/16777216:ℚ) (610870057729,610870057743) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16507157/16777216:ℚ) (9746076052291,9746076052296) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (15998699/16777216:ℚ) (9274573279360,9274573279368) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3924245/16777216:ℚ) (999875819350,999875819368) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw37,pw93,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw102.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100001 : Fin 3 → ℚ := ![(19491/131072:ℚ), (1897623/8388608:ℚ), (-279595/524288:ℚ)]

private def mixed_00010100001 : ℚ := (5781/32768:ℚ)

private def form_00010100001 : CornerBilinear := cornerBilinearOf 1 shift_00010100001 mixed_00010100001

private theorem check_00010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100001) (cross:=mixed_00010100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100001) (ps:=profiles) box_00010100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt17 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw20,pw20,pw65] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_split box_0001010000 false check_00010100000 check_00010100001

private def box_0001010001 : RayRectangle := box_000101000.half true true

private def box_00010100010 : RayRectangle := box_0001010001.half false false

private theorem check_00010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010 :=
  adaptiveCornerCheck_omitted (r:=box_00010100010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100011 : RayRectangle := box_0001010001.half false true

private def box_000101000110 : RayRectangle := box_00010100011.half true false

private theorem check_000101000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000110 :=
  adaptiveCornerCheck_omitted (r:=box_000101000110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101000111 : RayRectangle := box_00010100011.half true true

private theorem check_000101000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000111 :=
  adaptiveCornerCheck_omitted (r:=box_000101000111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011 :=
  adaptiveCornerCheck_split box_00010100011 true check_000101000110 check_000101000111

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_split box_0001010001 false check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def pw103 := cornerPower qLo qHi (4828915/33554432:ℚ) (463041105676,463041105689) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (32091891/33554432:ℚ) (9318021571023,9318021571031) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30822669/33554432:ℚ) (8740718607993,8740718608004) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9023219/33554432:ℚ) (1247256527554,1247256527574) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw76,pw93,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010010 : Fin 3 → ℚ := ![(20829/131072:ℚ), (1977903/8388608:ℚ), (-530225/1048576:ℚ)]

private def mixed_0001010010 : ℚ := (13493/65536:ℚ)

private def form_0001010010 : CornerBilinear := cornerBilinearOf 1 shift_0001010010 mixed_0001010010

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010010) (cross:=mixed_0001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010010) (ps:=profiles) box_0001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw20,pw31,pw107] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0001010011 : RayRectangle := box_000101001.half true true

private def pw108 := cornerPower qLo qHi (2003193/16777216:ℚ) (344416702991,344416703001) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16683257/16777216:ℚ) (9911381383325,9911381383329) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (15822599/16777216:ℚ) (9113291592726,9113291592735) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3051769/16777216:ℚ) (671214140564,671214140580) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw37,pw15,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (388257/4194304:ℚ) (230078951725,230078951734) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (4058273/4194304:ℚ) (9490858163689,9490858163696) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3806047/4194304:ℚ) (8573085521874,8573085521886) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (912545/4194304:ℚ) (891480689638,891480689655) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw116.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0001010011 : Fin 3 → ℚ := ![(12027/65536:ℚ), (2225769/8388608:ℚ), (-364981/1048576:ℚ)]

private def mixed_0001010011 : ℚ := (22093/65536:ℚ)

private def form_0001010011 : CornerBilinear := cornerBilinearOf 1 shift_0001010011 mixed_0001010011

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010011) (cross:=mixed_0001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010011) (ps:=profiles) box_0001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw20,pw31,pw117] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw118 := cornerPower qLo qHi (1364353/33554432:ℚ) (62459352211,62459352216) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (30724481/33554432:ℚ) (8696627674563,8696627674574) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (27995775/33554432:ℚ) (7504659203377,7504659203394) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (9752961/33554432:ℚ) (1410872853201,1410872853223) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw118,pw119,pw120,pw121]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw116.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(188657/524288:ℚ), (3497521/8388608:ℚ), (1400843/2097152:ℚ)]

private def mixed_00010101 : ℚ := (399179/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw31,pw19,pw66] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def box_00010110010 : RayRectangle := box_0001011001.half false false

private def box_000101100100 : RayRectangle := box_00010110010.half true false

private theorem check_000101100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101100101 : RayRectangle := box_00010110010.half true true

private theorem check_000101100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100101 :=
  adaptiveCornerCheck_omitted (r:=box_000101100101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110010 :=
  adaptiveCornerCheck_split box_00010110010 true check_000101100100 check_000101100101

private def box_00010110011 : RayRectangle := box_0001011001.half false true

private def pw123 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3554553/33554432:ℚ) (284916235814,284916235824) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (32914681/33554432:ℚ) (9699499638284,9699499638289) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (31048455/33554432:ℚ) (8842418724021,8842418724032) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (6700281/33554432:ℚ) (778162127092,778162127108) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw123,pw15,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (471539/8388608:ℚ) (104357535283,104357535289) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (8335859/8388608:ℚ) (9900518311783,9900518311787) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (7654925/8388608:ℚ) (8649667009457,8649667009468) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1257971/8388608:ℚ) (494265566378,494265566391) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw123,pw47,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (1461807/33554432:ℚ) (69676794408,69676794413) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32919087/33554432:ℚ) (9701557613631,9701557613636) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (29995473/33554432:ℚ) (8371852260576,8371852260589) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5656111/33554432:ℚ) (594916928012,594916928026) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw76,pw47,![pw132,pw133,pw134,pw135]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw136.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110011 : Fin 3 → ℚ := ![(124087/524288:ℚ), (2694573/8388608:ℚ), (80471/1048576:ℚ)]

private def mixed_00010110011 : ℚ := (6037/8192:ℚ)

private def form_00010110011 : CornerBilinear := cornerBilinearOf 1 shift_00010110011 mixed_00010110011

private theorem check_00010110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110011) (cross:=mixed_00010110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110011) (ps:=profiles) box_00010110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw20,pw19,pw122] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_split box_0001011001 false check_00010110010 check_00010110011

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00010110101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def box_00010110110 : RayRectangle := box_0001011011.half true false

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_omitted (r:=box_00010110110) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_omitted (r:=box_00010110111) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw137 := cornerPower qLo qHi (2029/16777216:ℚ) (6180275,6180278) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15730669/16777216:ℚ) (9029512729371,9029512729380) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13629459/16777216:ℚ) (7194008683948,7194008683967) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (4196333/16777216:ℚ) (1111963151266,1111963151285) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_000101110 : Fin 3 → ℚ := ![(923357/2097152:ℚ), (8378209/16777216:ℚ), (1392005/1048576:ℚ)]

private def mixed_000101110 : ℚ := (141977/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw20,pw19,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private def pw142 := cornerPower qLo qHi (349707/16777216:ℚ) (21659745919,21659745923) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16602635/16777216:ℚ) (9835574049751,9835574049755) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14854645/16777216:ℚ) (8245607474561,8245607474574) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2446859/16777216:ℚ) (472928508675,472928508688) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw76,pw46,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw147 := cornerPower qLo qHi (162987/8388608:ℚ) (19376625279,19376625283) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (8027307/8388608:ℚ) (9326001333323,9326001333330) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (7177045/8388608:ℚ) (7809584605368,7809584605384) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1735851/8388608:ℚ) (823387724305,823387724322) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw146,pw47,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (27161/33554432:ℚ) (125778491,125778494) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32533017/33554432:ℚ) (9521842736601,9521842736608) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (28284391/33554432:ℚ) (7627653100986,7627653101003) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (6318617/33554432:ℚ) (709087016886,709087016902) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw46,![pw151,pw152,pw153,pw154]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw29.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw155.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010111100 : Fin 3 → ℚ := ![(513929/1048576:ℚ), (9229179/16777216:ℚ), (1688379/524288:ℚ)]

private def mixed_00010111100 : ℚ := (68803/16384:ℚ)

private def form_00010111100 : CornerBilinear := cornerBilinearOf 1 shift_00010111100 mixed_00010111100

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111100) (cross:=mixed_00010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111100) (ps:=profiles) box_00010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw20,pw156,pw122] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00010111101 : RayRectangle := box_0001011110.half true true

private def box_000101111010 : RayRectangle := box_00010111101.half false false

private theorem check_000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111010 :=
  adaptiveCornerCheck_omitted (r:=box_000101111010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101111011 : RayRectangle := box_00010111101.half false true

private def pw157 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (82219/8388608:ℚ) (6550248179,6550248182) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8208683/8388608:ℚ) (9662184680134,9662184680139) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (7257813/8388608:ℚ) (7949339009113,7949339009129) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1392939/8388608:ℚ) (580915713222,580915713236) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw157,pw46,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw163 := cornerPower qLo qHi (159369/33554432:ℚ) (2077703846,2077703849) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33395063/33554432:ℚ) (9924825798055,9924825798059) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (28470921/33554432:ℚ) (7707534912829,7707534912846) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5083511/33554432:ℚ) (502327237543,502327237556) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw157,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (509217/33554432:ℚ) (13097720368,13097720372) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (33045215/33554432:ℚ) (9760538370215,9760538370220) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (27772193/33554432:ℚ) (7409887746933,7409887746951) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (5782239/33554432:ℚ) (616080239861,616080239875) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw146,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw29.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111011 : Fin 3 → ℚ := ![(21805/65536:ℚ), (7171951/16777216:ℚ), (-315887/131072:ℚ)]

private def mixed_000101111011 : ℚ := (-48133/16384:ℚ)

private def form_000101111011 : CornerBilinear := cornerBilinearOf 1 shift_000101111011 mixed_000101111011

private theorem check_000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111011) (cross:=mixed_000101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111011) (ps:=profiles) box_000101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw20,pw30,pw122] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_split box_00010111101 false check_000101111010 check_000101111011

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 true check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def pw171 := cornerPower qLo qHi (1320987/33554432:ℚ) (59342152386,59342152391) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (32233445/33554432:ℚ) (9383248829270,9383248829278) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (26486811/33554432:ℚ) (6873727400237,6873727400257) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7067621/33554432:ℚ) (846856634774,846856634791) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw171,pw172,pw173,pw174]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw46.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111 : Fin 3 → ℚ := ![(118403/524288:ℚ), (5714989/16777216:ℚ), (-2243029/1048576:ℚ)]

private def mixed_0001011111 : ℚ := (-20485/8192:ℚ)

private def form_0001011111 : CornerBilinear := cornerBilinearOf 1 shift_0001011111 mixed_0001011111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111) (cross:=mixed_0001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111) (ps:=profiles) box_0001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt26 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw20,pw30,pw117] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 false check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw175 := cornerPower qLo qHi (441647/16777216:ℚ) (31356135084,31356135088) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (13024559/16777216:ℚ) (6694566911814,6694566911835) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (12141265/16777216:ℚ) (5989389737762,5989389737786) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (8830255/16777216:ℚ) (3615738483098,3615738483126) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw175,pw176,pw177,pw178]⟩

private def shift_000110 : Fin 3 → ℚ := ![(441747/2097152:ℚ), (4157589/16777216:ℚ), (-2163733/4194304:ℚ)]

private def mixed_000110 : ℚ := (511/2048:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt5 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw156,pw156,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw179 := cornerPower qLo qHi (5288879/33554432:ℚ) (534869540087,534869540100) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (28265553/33554432:ℚ) (7619602778662,7619602778679) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (22066095/33554432:ℚ) (5146336018556,5146336018582) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (11488337/33554432:ℚ) (1828990655848,1828990655872) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw162,![pw179,pw180,pw181,pw182]⟩

private def gap23Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111 : Fin 3 → ℚ := ![(56603/1048576:ℚ), (3552553/16777216:ℚ), (-2768769/4194304:ℚ)]

private def mixed_000111 : ℚ := (-197725/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw31,pw30,pw50] (by decide +kernel) (gx:=gap2Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private theorem check_00100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private theorem check_0010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half false false

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000101 : RayRectangle := box_001000010.half false true

private def box_00100001010 : RayRectangle := box_0010000101.half true false

private def box_001000010100 : RayRectangle := box_00100001010.half false false

private theorem check_001000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010100 :=
  adaptiveCornerCheck_omitted (r:=box_001000010100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(704262036380,704262036395),
    (4110497302741,4110497302810),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010101 : RayRectangle := box_00100001010.half false true

private def pw183 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw184 := cornerPower qLo qHi (451569/16777216:ℚ) (32479966235,32479966239) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16325647/16777216:ℚ) (9576768649491,9576768649497) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (13558769/16777216:ℚ) (7134960094651,7134960094670) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (3218447/16777216:ℚ) (730239528612,730239528627) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw183,pw162,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (1686387/33554432:ℚ) (87390124883,87390124889) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (32916621/33554432:ℚ) (9700405762817,9700405762822) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (26852211/33554432:ℚ) (7024629637100,7024629637120) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5653645/33554432:ℚ) (594505877608,594505877622) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw183,pw46,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (2129279/33554432:ℚ) (126467796783,126467796789) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (32473729/33554432:ℚ) (9494354248751,9494354248757) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (26246527/33554432:ℚ) (6775155947138,6775155947159) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6259329/33554432:ℚ) (698570589350,698570589365) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw46,![pw192,pw193,pw194,pw195]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010101 : Fin 3 → ℚ := ![(106439/524288:ℚ), (5427853/16777216:ℚ), (-221259/131072:ℚ)]

private def mixed_001000010101 : ℚ := (-25043/16384:ℚ)

private def form_001000010101 : CornerBilinear := cornerBilinearOf 1 shift_001000010101 mixed_001000010101

private theorem check_001000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010101) (cross:=mixed_001000010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010101) (ps:=profiles) box_001000010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw20,pw29,pw122] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001010 :=
  adaptiveCornerCheck_split box_00100001010 false check_001000010100 check_001000010101

private def box_00100001011 : RayRectangle := box_0010000101.half true true

private theorem check_00100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011 :=
  adaptiveCornerCheck_omitted (r:=box_00100001011) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_split box_0010000101 true check_00100001010 check_00100001011

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw196 := cornerPower qLo qHi (1883199/33554432:ℚ) (104098345849,104098345856) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (35865537/33554432:ℚ) (11113450446159,11113450446170) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31243327/33554432:ℚ) (8930542955193,8930542955203) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw196,pw197,pw198,pw196]⟩

private def pw199 := cornerPower qLo qHi (329625/2097152:ℚ) (532486565916,532486565930) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2291815/2097152:ℚ) (11510647317740,11510647317753) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1902489/2097152:ℚ) (8569269384271,8569269384282) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw199,pw200,pw201,pw199]⟩

private def pw202 := cornerPower qLo qHi (3643627/33554432:ℚ) (296315131226,296315131236) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (34105109/33554432:ℚ) (10261361129961,10261361129966) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (28809451/33554432:ℚ) (7853293920410,7853293920426) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (550677/33554432:ℚ) (14827741251,14827741255) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (7163167/33554432:ℚ) (865073715241,865073715258) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (34779873/33554432:ℚ) (10584996157316,10584996157323) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (28134687/33554432:ℚ) (7563764530116,7563764530134) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (2968863/33554432:ℚ) (214181183403,214181183412) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw206,pw207,pw208,pw209]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw116.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100010 : Fin 3 → ℚ := ![(465463/2097152:ℚ), (2615653/8388608:ℚ), (-2323561/2097152:ℚ)]

private def mixed_00100010 : ℚ := (-128739/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw21,pw19,pw102] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def pw210 := cornerPower qLo qHi (6249529/16777216:ℚ) (2090513605263,2090513605288) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (18916295/16777216:ℚ) (12094897566619,12094897566637) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (14638137/16777216:ℚ) (8055939406856,8055939406871) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (14499127/33554432:ℚ) (2645007606554,2645007606581) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (35832521/33554432:ℚ) (11097239884388,11097239884399) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (27082039/33554432:ℚ) (7120161854984,7120161855004) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (10304823/33554432:ℚ) (1539483003497,1539483003520) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw76,pw3,![pw213,pw214,pw215,pw216]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw75.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(318887/2097152:ℚ), (2251077/8388608:ℚ), (-1958985/2097152:ℚ)]

private def mixed_0010010 : ℚ := (-55451/262144:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw217,pw19,pw48] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half false true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half true false

private def pw218 := cornerPower qLo qHi (1483407/16777216:ℚ) (213946941589,213946941598) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16342385/16777216:ℚ) (9592335521073,9592335521078) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (13017743/16777216:ℚ) (6689015012913,6689015012934) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2710897/16777216:ℚ) (556330386454,556330386468) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw223 := cornerPower qLo qHi (1560171/16777216:ℚ) (231758454448,231758454457) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (15217045/16777216:ℚ) (8566711066958,8566711066970) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (12045931/16777216:ℚ) (5915021787091,5915021787115) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4731285/16777216:ℚ) (1344873600250,1344873600271) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw222,pw162,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (4863617/33554432:ℚ) (468326220726,468326220739) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (30787967/33554432:ℚ) (8725126410115,8725126410126) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (23737985/33554432:ℚ) (5777907198055,5777907198080) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7719295/33554432:ℚ) (973914673932,973914673950) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw222,pw47,![pw227,pw228,pw229,pw230]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw92.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := 4*(pw46.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_001010000 : Fin 3 → ℚ := ![(297797/2097152:ℚ), (4660099/16777216:ℚ), (-1181939/1048576:ℚ)]

private def mixed_001010000 : ℚ := (-12181/16384:ℚ)

private def form_001010000 : CornerBilinear := cornerBilinearOf 1 shift_001010000 mixed_001010000

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000) (cross:=mixed_001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000) (ps:=profiles) box_001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw231,pw20,pw29,pw65] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_001010001 : RayRectangle := box_00101000.half true true

private def pw232 := cornerPower qLo qHi (4695609/33554432:ℚ) (442945354877,442945354889) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (33053127/33554432:ℚ) (9764242625186,9764242625190) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (25667129/33554432:ℚ) (6539639308419,6539639308440) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3692999/33554432:ℚ) (302704150826,302704150836) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (6650305/33554432:ℚ) (768982857982,768982857998) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31098431/33554432:ℚ) (8864987911867,8864987911877) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (23427521/33554432:ℚ) (5658593741489,5658593741513) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (5932607/33554432:ℚ) (641665787757,641665787772) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw222,pw15,![pw236,pw237,pw238,pw239]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw136.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw240 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_001010001 : Fin 3 → ℚ := ![(129121/1048576:ℚ), (4505737/16777216:ℚ), (-1027577/1048576:ℚ)]

private def mixed_001010001 : ℚ := (-57893/131072:ℚ)

private def form_001010001 : CornerBilinear := cornerBilinearOf 1 shift_001010001 mixed_001010001

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010001) (cross:=mixed_001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010001) (ps:=profiles) box_001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw20,pw240,pw75] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 true check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw241 := cornerPower qLo qHi (10303637/33554432:ℚ) (1539202186480,1539202186502) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (31639403/33554432:ℚ) (9110646647890,9110646647899) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (22886549/33554432:ℚ) (5452898914526,5452898914551) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2279275/33554432:ℚ) (140876330753,140876330760) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw222,pw17,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (6185389/16777216:ℚ) (2056609977216,2056609977240) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (14786131/16777216:ℚ) (8185410861540,8185410861554) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (10379693/16777216:ℚ) (4671746092003,4671746092030) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (2203219/16777216:ℚ) (400496228532,400496228544) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw245,pw246,pw247,pw248]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(-71385/2097152:ℚ), (2814189/16777216:ℚ), (-2482011/4194304:ℚ)]

private def mixed_0010101 : ℚ := (25349/131072:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt35 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw31,pw249,pw107] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw250 := cornerPower qLo qHi (13778363/16777216:ℚ) (7318977353746,7318977353764) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (19776069/16777216:ℚ) (12977712149594,12977712149619) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw250,pw251,pw250,pw250]⟩

private def pw252 := cornerPower qLo qHi (1856351/2097152:ℚ) (8242231972657,8242231972671) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2337953/2097152:ℚ) (11880084495621,11880084495637) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1594207/2097152:ℚ) (6475218502887,6475218502909) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw252,pw253,pw254,pw254]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw255 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(15119/131072:ℚ), (2246921/8388608:ℚ), (-1956907/2097152:ℚ)]

private def mixed_001100 : ℚ := (-144821/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt52 pt44 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw32,pw30,pw255] (by decide +kernel) (gx:=gap26Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw256 := cornerPower qLo qHi (18801515/33554432:ℚ) (3992928331480,3992928331507) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (23141525/33554432:ℚ) (5549498688592,5549498688617) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (43967339/33554432:ℚ) (15347702015905,15347702015952) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw256,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (9360043/33554432:ℚ) (1321851282333,1321851282354) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (24194389/33554432:ℚ) (5954968692159,5954968692183) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (17748651/33554432:ℚ) (3644381831796,3644381831824) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (15805781/33554432:ℚ) (3032647817839,3032647817866) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw17,pw162,![pw259,pw260,pw261,pw262]⟩

private def gap35Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw264 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0100 : Fin 3 → ℚ := ![(30785/1048576:ℚ), (3346009/16777216:ℚ), (-11590871/16777216:ℚ)]

private def mixed_0100 : ℚ := (-206529/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt35 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw263,pw255,pw255,pw264] (by decide +kernel) (gx:=gap10Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw265 := cornerPower qLo qHi (3737331/8388608:ℚ) (2776353441622,2776353441649) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (4651277/8388608:ℚ) (3927019481164,3927019481192) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (12125939/8388608:ℚ) (17932233414369,17932233414442) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw162,pw0,![pw265,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (6801425/16777216:ℚ) (2390586881285,2390586881311) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (9975791/16777216:ℚ) (4386912457468,4386912457495) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw162,pw162,![pw268,pw269,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-48503/4194304:ℚ), (1587183/8388608:ℚ), (-5887479/8388608:ℚ)]

private def mixed_0101 : ℚ := (-48827/524288:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw16,pw249,pw270] (by decide +kernel) (gx:=gap23Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw271 := cornerPower qLo qHi (19933831/33554432:ℚ) (4380727874721,4380727874748) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (30397817/33554432:ℚ) (8550533812301,8550533812313) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (3156615/33554432:ℚ) (236043027951,236043027960) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw271,pw272,pw271,pw273]⟩

private def pw274 := cornerPower qLo qHi (12112811/16777216:ℚ) (5967157505673,5967157505696) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (13053013/16777216:ℚ) (6717762164359,6717762164380) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (7918507/16777216:ℚ) (3042151449018,3042151449045) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (470101/16777216:ℚ) (34617858310,34617858314) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw274,pw275,pw276,pw277]⟩

private def gap36Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(30785/1048576:ℚ), (3346009/16777216:ℚ), (-3348799/4194304:ℚ)]

private def mixed_01100 : ℚ := (-220627/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt58 pt55 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw156,pw263,pw18] (by decide +kernel) (gx:=gap10Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw278 := cornerPower qLo qHi (9925933/8388608:ℚ) (13056637314092,13056637314118) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (6851283/8388608:ℚ) (7255264960495,7255264960513) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (3634477/8388608:ℚ) (2656229407430,2656229407457) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw278,pw279,pw280,pw280]⟩

private def pw281 := cornerPower qLo qHi (22152787/16777216:ℚ) (15535255766157,15535255766206) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (11401645/16777216:ℚ) (5421491315263,5421491315289) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (5375571/16777216:ℚ) (1646495300189,1646495300212) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw162,pw0,![pw281,pw282,pw283,pw283]⟩

private def gap37Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(-48503/4194304:ℚ), (1587183/8388608:ℚ), (-3481377/4194304:ℚ)]

private def mixed_0111 : ℚ := (-359035/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw255,pw50,pw92] (by decide +kernel) (gx:=gap23Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw285 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw286 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw285,pw285,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw287,pw288,pw288,pw288]⟩

private def gap38Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw289 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2892787/33554432:ℚ), (2099091/16777216:ℚ), (-12850233/16777216:ℚ)]

private def mixed_1 : ℚ := (-6496561/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw263,pw86,pw290] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100011Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001011Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100011Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

