-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p07
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:30:57.824482+00:00
-- url     : https://prove2.me/submissions/ac4f623a-dd1a-4d95-925e-518b15648700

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

namespace HlawkaExplicitHighZeroBox11001001Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(3999944889/8388608000:ℚ), (782582789/2097152000:ℚ), (251666391/1677721600:ℚ)]⟩,
  ⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩,
  ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(999999161/2097152000:ℚ), (3190309647/8388608000:ℚ), (1198301709/8388608000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812486039/1677721600:ℚ), (306788097/838860800:ℚ), (251659367/1677721600:ℚ)]⟩,
  ⟨![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)]⟩,
  ⟨![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203133563/419430400:ℚ), (3187625077/8388608000:ℚ), (1138311663/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (7795373/8388608:ℚ) (8902545251834,8902545251844) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8319661/8388608:ℚ) (9870043502701,9870043502705) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8457555/8388608:ℚ) (10130582821796,10130582821800) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (479161/524288:ℚ) (8670542365481,8670542365492) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (511929/524288:ℚ) (9628962489701,9628962489706) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (520263/524288:ℚ) (9878594697384,9878594697387) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (495545/524288:ℚ) (9145117923664,9145117923672) (by decide +kernel)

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

private def shift_00000000000 : Fin 3 → ℚ := ![(9805/524288:ℚ), (4591747/16777216:ℚ), (-743487/1048576:ℚ)]

private def mixed_00000000000 : ℚ := (47/32768:ℚ)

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

private def pw22 := cornerPower qLo qHi (30286969/33554432:ℚ) (8501167122750,8501167122762) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33432697/33554432:ℚ) (9942558834157,9942558834160) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33676167/33554432:ℚ) (10057563199162,10057563199165) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (15461949/16777216:ℚ) (8786261186877,8786261186888) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16510525/16777216:ℚ) (9749227967340,9749227967345) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16781763/16777216:ℚ) (10004295942631,10004295942634) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15724093/16777216:ℚ) (9023530751375,9023530751385) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw25,pw3,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (15014703/16777216:ℚ) (8386868138908,8386868138921) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (16587567/16777216:ℚ) (9821429732671,9821429732675) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (16704721/16777216:ℚ) (9931599763654,9931599763657) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (15276847/16777216:ℚ) (8620132696272,8620132696284) (by decide +kernel)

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

private def shift_0000000000100 : Fin 3 → ℚ := ![(685/32768:ℚ), (2348261/8388608:ℚ), (-368251/524288:ℚ)]

private def mixed_0000000000100 : ℚ := (31/8192:ℚ)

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

private def pw38 := cornerPower qLo qHi (14568253/16777216:ℚ) (7995067082745,7995067082760) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (16665405/16777216:ℚ) (9894576973888,9894576973892) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (16626883/16777216:ℚ) (9858351391918,9858351391922) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (14830397/16777216:ℚ) (8224284496912,8224284496925) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw25,pw37,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (28878989/33554432:ℚ) (7883359144449,7883359144465) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33073293/33554432:ℚ) (9773686326632,9773686326637) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (32986995/33554432:ℚ) (9733296778549,9733296778554) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (29927565/33554432:ℚ) (8341831754142,8341831754155) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw37,![pw42,pw43,pw44,pw45]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000000011 : Fin 3 → ℚ := ![(5705/262144:ℚ), (4734577/16777216:ℚ), (-733965/1048576:ℚ)]

private def mixed_000000000011 : ℚ := (77/16384:ℚ)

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

private def pw50 := cornerPower qLo qHi (28363959/33554432:ℚ) (7661690673737,7661690673754) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32558263/33554432:ℚ) (9533556778773,9533556778779) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32453449/33554432:ℚ) (9484958294979,9484958294985) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (30461111/33554432:ℚ) (8578769391187,8578769391199) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw50,pw51,pw52,pw53]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000001 : Fin 3 → ℚ := ![(2675/131072:ℚ), (1167283/4194304:ℚ), (-1477297/2097152:ℚ)]

private def mixed_0000000001 : ℚ := (103/32768:ℚ)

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

private def pw55 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (28245259/33554432:ℚ) (7610933753284,7610933753301) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33488139/33554432:ℚ) (9968704227640,9968704227644) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (33096437/33554432:ℚ) (9784528771961,9784528771965) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (28769547/33554432:ℚ) (7836060309489,7836060309505) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw25,pw55,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (27987801/33554432:ℚ) (7501271561282,7501271561299) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33230681/33554432:ℚ) (9847506527411,9847506527415) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32829607/33554432:ℚ) (9659794476555,9659794476561) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (29036377/33554432:ℚ) (7951563345861,7951563345876) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000010010 : Fin 3 → ℚ := ![(6279/262144:ℚ), (4839311/16777216:ℚ), (-181621/262144:ℚ)]

private def mixed_0000000010010 : ℚ := (59/8192:ℚ)

private def form_0000000010010 : CornerBilinear := cornerBilinearOf 1 shift_0000000010010 mixed_0000000010010

private theorem check_0000000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000010010) (cross:=mixed_0000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000010010) (ps:=profiles) box_0000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw19,pw19,pw36] (by decide +kernel) (gx:=gap4Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def pw65 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw66 := cornerPower qLo qHi (27098345/33554432:ℚ) (7126957824208,7126957824227) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33389801/33554432:ℚ) (9922347289370,9922347289373) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (32670487/33554432:ℚ) (9585692557964,9585692557970) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (28146921/33554432:ℚ) (7568978140914,7568978140931) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw65,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (26583595/33554432:ℚ) (6913579284162,6913579284183) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (32875051/33554432:ℚ) (9680996314276,9680996314281) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (32136661/33554432:ℚ) (9338633167092,9338633167099) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (28680747/33554432:ℚ) (7797759823043,7797759823059) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw74.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000000110 : Fin 3 → ℚ := ![(6589/262144:ℚ), (4882779/16777216:ℚ), (-180847/262144:ℚ)]

private def mixed_00000000110 : ℚ := (35/4096:ℚ)

private def form_00000000110 : CornerBilinear := cornerBilinearOf 1 shift_00000000110 mixed_00000000110

private theorem check_00000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000110) (cross:=mixed_00000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000110) (ps:=profiles) box_00000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw19,pw19,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00000000111 : RayRectangle := box_0000000011.half true true

private def box_000000001110 : RayRectangle := box_00000000111.half false false

private def box_0000000011100 : RayRectangle := box_000000001110.half true false

private theorem check_0000000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011100 :=
  adaptiveCornerCheck_omitted (r:=box_0000000011100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(7527459094576,7527459094594),
    (9151649036351,9151649036368),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000011101 : RayRectangle := box_000000001110.half true true

private theorem check_0000000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011101 :=
  adaptiveCornerCheck_omitted (r:=box_0000000011101) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(7086352276654,7086352276674),
    (8955486226506,8955486226527),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001110 :=
  adaptiveCornerCheck_split box_000000001110 true check_0000000011100 check_0000000011101

private def box_000000001111 : RayRectangle := box_00000000111.half false true

private def pw75 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3355121/4194304:ℚ) (7019968505209,7019968505228) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4141553/4194304:ℚ) (9801396686109,9801396686113) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (4050447/4194304:ℚ) (9461866177238,9461866177244) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (3551729/4194304:ℚ) (7683053833363,7683053833380) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw75,pw65,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw81 := cornerPower qLo qHi (25067737/33554432:ℚ) (6299247190784,6299247190807) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33456345/33554432:ℚ) (9953707682164,9953707682168) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (32079655/33554432:ℚ) (9312391181696,9312391181703) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (26640601/33554432:ℚ) (6937091903807,6937091903827) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw75,pw80,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (24810579/33554432:ℚ) (6197133102690,6197133102713) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33199187/33554432:ℚ) (9832718391492,9832718391497) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31812525/33554432:ℚ) (9189784840888,9189784840897) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (26907731/33554432:ℚ) (7047663899484,7047663899503) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw80,![pw85,pw86,pw87,pw88]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001111 : Fin 3 → ℚ := ![(3783/131072:ℚ), (5036923/16777216:ℚ), (-177885/262144:ℚ)]

private def mixed_000000001111 : ℚ := (215/16384:ℚ)

private def form_000000001111 : CornerBilinear := cornerBilinearOf 1 shift_000000001111 mixed_000000001111

private theorem check_000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001111) (cross:=mixed_000000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001111) (ps:=profiles) box_000000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw19,pw16,pw46] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000111 :=
  adaptiveCornerCheck_split box_00000000111 false check_000000001110 check_000000001111

private theorem check_0000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011 :=
  adaptiveCornerCheck_split box_0000000011 true check_00000000110 check_00000000111

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_split box_000000001 false check_0000000010 check_0000000011

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw90 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw90,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (23782031/33554432:ℚ) (5794908717823,5794908717847) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32170639/33554432:ℚ) (9354287466239,9354287466246) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (30743921/33554432:ℚ) (8705350595364,8705350595375) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (27976335/33554432:ℚ) (7496401381481,7496401381499) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw37,pw80,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw89.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12897/524288:ℚ), (2422019/8388608:ℚ), (-2910875/4194304:ℚ)]

private def mixed_00000001 : ℚ := (961/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw19,pw98] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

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

private def box_000000101 : RayRectangle := box_00000010.half true true

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_omitted (r:=box_000000101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def box_0000001100 : RayRectangle := box_000000110.half false false

private def box_00000011000 : RayRectangle := box_0000001100.half true false

private def pw99 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw100 := cornerPower qLo qHi (23045547/33554432:ℚ) (5513063164342,5513063164367) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (33531307/33554432:ℚ) (9989078977982,9989078977985) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (31480405/33554432:ℚ) (9038187648855,9038187648864) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (25142699/33554432:ℚ) (6329129434387,6329129434409) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw99,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (24296287/33554432:ℚ) (5994768759766,5994768759790) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32684895/33554432:ℚ) (9592393665543,9592393665549) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (31278241/33554432:ℚ) (8946365673265,8946365673275) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (27442015/33554432:ℚ) (7270747332445,7270747332464) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw21,pw80,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (22531873/33554432:ℚ) (5319571119094,5319571119120) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (33017633/33554432:ℚ) (9747629034684,9747629034689) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (30945503/33554432:ℚ) (8795992509397,8795992509408) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (25677601/33554432:ℚ) (6543868690742,6543868690763) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw21,pw99,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw112.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011000 : Fin 3 → ℚ := ![(4353/131072:ℚ), (5201131/16777216:ℚ), (-174479/262144:ℚ)]

private def mixed_00000011000 : ℚ := (309/16384:ℚ)

private def form_00000011000 : CornerBilinear := cornerBilinearOf 1 shift_00000011000 mixed_00000011000

private theorem check_00000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011000) (cross:=mixed_00000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011000) (ps:=profiles) box_00000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw19,pw16,pw64] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00000011001 : RayRectangle := box_0000001100.half true true

private def box_000000110010 : RayRectangle := box_00000011001.half false false

private theorem check_000000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110010 :=
  adaptiveCornerCheck_omitted (r:=box_000000110010) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(6027300907003,6027300907026),
    (8553695213410,8553695213437),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000110011 : RayRectangle := box_00000011001.half false true

private def box_0000001100110 : RayRectangle := box_000000110011.half true false

private def pw113 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (22788703/33554432:ℚ) (5415995590674,5415995590699) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (33274463/33554432:ℚ) (9868078167446,9868078167450) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (31212961/33554432:ℚ) (8916789757732,8916789757742) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (25410143/33554432:ℚ) (6436165714834,6436165714856) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw113,pw99,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (10954799/16777216:ℚ) (5088606894413,5088606894439) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (16721967/16777216:ℚ) (9947855942051,9947855942055) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (15521745/16777216:ℚ) (8840177687090,8840177687101) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (12265519/16777216:ℚ) (6086831289666,6086831289690) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw113,pw118,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (5413241/8388608:ℚ) (4994460252620,4994460252647) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8296825/8388608:ℚ) (9827138934665,9827138934669) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7693959/8388608:ℚ) (8719678169810,8719678169821) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6199673/8388608:ℚ) (6192427835255,6192427835278) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw21,pw118,![pw123,pw124,pw125,pw126]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw36.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw127.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000001100110 : Fin 3 → ℚ := ![(4813/131072:ℚ), (5327047/16777216:ℚ), (-343253/524288:ℚ)]

private def mixed_0000001100110 : ℚ := (49/2048:ℚ)

private def form_0000001100110 : CornerBilinear := cornerBilinearOf 1 shift_0000001100110 mixed_0000001100110

private theorem check_0000001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001100110) (cross:=mixed_0000001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001100110) (ps:=profiles) box_0000001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw19,pw18,pw128] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0000001100111 : RayRectangle := box_000000110011.half true true

private theorem check_0000001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100111 :=
  adaptiveCornerCheck_omitted (r:=box_0000001100111) (main:=1) ![⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(6027300907003,6027300907026),
    (8451144436577,8451144436606),
    (8138039096533,8138039096566)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110011 :=
  adaptiveCornerCheck_split box_000000110011 true check_0000001100110 check_0000001100111

private theorem check_00000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011001 :=
  adaptiveCornerCheck_split box_00000011001 false check_000000110010 check_000000110011

private theorem check_0000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100 :=
  adaptiveCornerCheck_split box_0000001100 true check_00000011000 check_00000011001

private def box_0000001101 : RayRectangle := box_000000110.half false true

private def pw129 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw130 := cornerPower qLo qHi (20776395/33554432:ℚ) (4677814385117,4677814385144) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33359307/33554432:ℚ) (9907988496075,9907988496079) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (30603829/33554432:ℚ) (8642562143459,8642562143471) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (23922123/33554432:ℚ) (5849105934548,5849105934572) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw21,pw129,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (20263645/33554432:ℚ) (4496162315983,4496162316010) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32846557/33554432:ℚ) (9667700470351,9667700470357) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (30068003/33554432:ℚ) (8403959978904,8403959978917) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (24457949/33554432:ℚ) (6058112404919,6058112404943) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw37,pw129,![pw134,pw135,pw136,pw137]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw138.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001101 : Fin 3 → ℚ := ![(4767/131072:ℚ), (5302771/16777216:ℚ), (-689533/1048576:ℚ)]

private def mixed_0000001101 : ℚ := (753/32768:ℚ)

private def form_0000001101 : CornerBilinear := cornerBilinearOf 1 shift_0000001101 mixed_0000001101

private theorem check_0000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001101) (cross:=mixed_0000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001101) (ps:=profiles) box_0000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt19 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw19,pw18,pw64] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_split box_000000110 false check_0000001100 check_0000001101

private def box_000000111 : RayRectangle := box_00000011.half true true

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

private def pw139 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2565001/4194304:ℚ) (4586652195394,4586652195421) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4137865/4194304:ℚ) (9787566707578,9787566707582) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3791991/4194304:ℚ) (8522958240621,8522958240633) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3023753/4194304:ℚ) (5953265964679,5953265964702) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw139,pw129,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw145 := cornerPower qLo qHi (9387469/16777216:ℚ) (3983986139466,3983986139493) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (16727501/16777216:ℚ) (9953074401404,9953074401408) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (14991923/16777216:ℚ) (8366709417626,8366709417639) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (11222477/16777216:ℚ) (5287083155149,5287083155175) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw139,pw144,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (9259573/16777216:ℚ) (3898300521740,3898300521768) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (16599605/16777216:ℚ) (9832729188243,9832729188247) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (14857675/16777216:ℚ) (8248273399439,8248273399453) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11356725/16777216:ℚ) (5387676346872,5387676346897) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw37,pw144,![pw149,pw150,pw151,pw152]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw46.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw153.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111101 : Fin 3 → ℚ := ![(11491/262144:ℚ), (5559303/16777216:ℚ), (-663947/1048576:ℚ)]

private def mixed_000000111101 : ℚ := (571/16384:ℚ)

private def form_000000111101 : CornerBilinear := cornerBilinearOf 1 shift_000000111101 mixed_000000111101

private theorem check_000000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111101) (cross:=mixed_000000111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111101) (ps:=profiles) box_000000111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw19,pw36,pw89] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def box_0000010 : RayRectangle := box_000001.half true false

private def pw154 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw80,pw0,![pw154,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (21725397/33554432:ℚ) (5020966679163,5020966679189) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (30114005/33554432:ℚ) (8424347731170,8424347731183) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (28606251/33554432:ℚ) (7765682274909,7765682274925) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw157,pw158,pw159,pw158]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw89.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(53439/2097152:ℚ), (4856995/16777216:ℚ), (-1453817/2097152:ℚ)]

private def mixed_0000010 : ℚ := (4307/524288:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw16,pw160] (by decide +kernel) (gx:=gap20Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def box_00000110 : RayRectangle := box_0000011.half false false

private def box_000001100 : RayRectangle := box_00000110.half true false

private def pw161 := cornerPower qLo qHi (22753631/33554432:ℚ) (5402790461842,5402790461867) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (31142239/33554432:ℚ) (8884789086392,8884789086402) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (29675169/33554432:ℚ) (8230602847938,8230602847952) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (29045087/33554432:ℚ) (7955344160125,7955344160140) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw65,pw80,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (9619227/16777216:ℚ) (4140999700944,4140999700971) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15910683/16777216:ℚ) (9193833049484,9193833049492) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14498021/16777216:ℚ) (7934063483640,7934063483655) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (12764955/16777216:ℚ) (6484313262742,6484313262764) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw65,pw129,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_000001100 : Fin 3 → ℚ := ![(19715/524288:ℚ), (5320887/16777216:ℚ), (-344077/524288:ℚ)]

private def mixed_000001100 : ℚ := (3209/131072:ℚ)

private def form_000001100 : CornerBilinear := cornerBilinearOf 1 shift_000001100 mixed_000001100

private theorem check_000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001100) (cross:=mixed_000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001100) (ps:=profiles) box_000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt27 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw19,pw18,pw46] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_000001101 : RayRectangle := box_00000110.half true true

private def box_0000011010 : RayRectangle := box_000001101.half false false

private def box_00000110100 : RayRectangle := box_0000011010.half true false

private def pw170 := cornerPower qLo qHi (4937749/8388608:ℚ) (4317214423523,4317214423550) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8083477/8388608:ℚ) (9429643403087,9429643403094) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (7383019/8388608:ℚ) (8167787975607,8167787975621) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (6248469/8388608:ℚ) (6269854921751,6269854921774) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw55,pw129,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (140685/262144:ℚ) (3729040622585,3729040622612) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (255373/262144:ℚ) (9593718929577,9593718929583) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (227955/262144:ℚ) (8013225396388,8013225396403) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (181645/262144:ℚ) (5590998333980,5590998334005) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw55,pw144,![pw174,pw175,pw176,pw177]⟩

private def shift_00000110100 : Fin 3 → ℚ := ![(23469/524288:ℚ), (5572939/16777216:ℚ), (-662799/1048576:ℚ)]

private def mixed_00000110100 : ℚ := (1183/32768:ℚ)

private def form_00000110100 : CornerBilinear := cornerBilinearOf 1 shift_00000110100 mixed_00000110100

private theorem check_00000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000110100) (cross:=mixed_00000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000110100) (ps:=profiles) box_00000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw19,pw36,pw89] (by decide +kernel) (gx:=gap8Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00000110101 : RayRectangle := box_0000011010.half true true

private def box_000001101010 : RayRectangle := box_00000110101.half false false

private theorem check_000001101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001101010 :=
  adaptiveCornerCheck_omitted (r:=box_000001101010) (main:=1) ![⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(5226462785597,5226462785623),
    (8138039096533,8138039096566),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000001101011 : RayRectangle := box_00000110101.half false true

private def pw178 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (18263393/33554432:ℚ) (3813317348705,3813317348733) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (32943457/33554432:ℚ) (9712943378779,9712943378784) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (29446815/33554432:ℚ) (8130444660738,8130444660752) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (22981985/33554432:ℚ) (5488982310867,5488982310892) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw178,pw144,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw184 := cornerPower qLo qHi (16530917/33554432:ℚ) (3256106561419,3256106561446) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (33308133/33554432:ℚ) (9883909305258,9883909305261) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (29082139/33554432:ℚ) (7971435007619,7971435007635) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (21249509/33554432:ℚ) (4847768444770,4847768444797) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw178,pw183,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (16275977/33554432:ℚ) (3176876310014,3176876310041) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (33053193/33554432:ℚ) (9764273527371,9764273527375) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (28812791/33554432:ℚ) (7854737022493,7854737022509) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (21518857/33554432:ℚ) (4945521427062,4945521427088) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw55,pw183,![pw188,pw189,pw190,pw191]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw64.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw192.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000001101011 : Fin 3 → ℚ := ![(3347/65536:ℚ), (5766745/16777216:ℚ), (-641385/1048576:ℚ)]

private def mixed_000001101011 : ℚ := (773/16384:ℚ)

private def form_000001101011 : CornerBilinear := cornerBilinearOf 1 shift_000001101011 mixed_000001101011

private theorem check_000001101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001101011) (cross:=mixed_000001101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001101011) (ps:=profiles) box_000001101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw19,pw36,pw169] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110101 :=
  adaptiveCornerCheck_split box_00000110101 false check_000001101010 check_000001101011

private theorem check_0000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011010 :=
  adaptiveCornerCheck_split box_0000011010 true check_00000110100 check_00000110101

private def box_0000011011 : RayRectangle := box_000001101.half false true

private def pw193 := cornerPower qLo qHi (1970785/4194304:ℚ) (3020644109772,3020644109799) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4067937/4194304:ℚ) (9526704305074,9526704305080) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3534239/4194304:ℚ) (7623174567067,7623174567084) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2757217/4194304:ℚ) (5143246449913,5143246449939) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw65,pw183,![pw193,pw194,pw195,pw196]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw74.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw192.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000011011 : Fin 3 → ℚ := ![(25971/524288:ℚ), (2849279/8388608:ℚ), (-325263/524288:ℚ)]

private def mixed_0000011011 : ℚ := (2845/65536:ℚ)

private def form_0000011011 : CornerBilinear := cornerBilinearOf 1 shift_0000011011 mixed_0000011011

private theorem check_0000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011011) (cross:=mixed_0000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011011) (ps:=profiles) box_0000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw19,pw36,pw128] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001101 :=
  adaptiveCornerCheck_split box_000001101 false check_0000011010 check_0000011011

private theorem check_00000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000110 :=
  adaptiveCornerCheck_split box_00000110 true check_000001100 check_000001101

private def box_00000111 : RayRectangle := box_0000011.half false true

private def pw198 := cornerPower qLo qHi (7373839/16777216:ℚ) (2717232434971,2717232434997) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (15762447/16777216:ℚ) (9058440777379,9058440777388) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (13597681/16777216:ℚ) (7167441744062,7167441744081) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (11568143/16777216:ℚ) (5547507554954,5547507554979) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw80,pw183,![pw198,pw199,pw200,pw201]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw192.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000111 : Fin 3 → ℚ := ![(24619/524288:ℚ), (697175/2097152:ℚ), (-2667831/4194304:ℚ)]

private def mixed_00000111 : ℚ := (301/8192:ℚ)

private def form_00000111 : CornerBilinear := cornerBilinearOf 1 shift_00000111 mixed_00000111

private theorem check_00000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000111) (cross:=mixed_00000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000111) (ps:=profiles) box_00000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt40 pt32 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw19,pw36,pw36] (by decide +kernel) (gx:=gap11Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_split box_0000011 false check_00000110 check_00000111

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw202 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw183,pw0,![pw202,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (83495/262144:ℚ) (1631040329962,1631040329985) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (214567/262144:ℚ) (7280223763292,7280223763311) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (178649/262144:ℚ) (5445545652103,5445545652129) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw183,pw183,![pw205,pw206,pw207,pw206]⟩

private def pw208 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw192.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(96615/524288:ℚ), (7155243/16777216:ℚ), (-3800089/8388608:ℚ)]

private def mixed_00001 : ℚ := (319467/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw16,pw36,pw209] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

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

private def pw210 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw211 := cornerPower qLo qHi (7278689/16777216:ℚ) (2661869921138,2661869921165) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16715873/16777216:ℚ) (9942110581727,9942110581730) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14217119/16777216:ℚ) (7691801095616,7691801095632) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (9900129/16777216:ℚ) (4334293415708,4334293415735) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw55,pw210,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (14049749/33554432:ℚ) (2516258622309,2516258622335) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (32924117/33554432:ℚ) (9703907246832,9703907246837) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (27893291/33554432:ℚ) (7461163329332,7461163329350) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (20341205/33554432:ℚ) (4523468867794,4523468867821) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw65,pw210,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw219.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw219 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010010010 : Fin 3 → ℚ := ![(31135/524288:ℚ), (2994635/8388608:ℚ), (-614187/1048576:ℚ)]

private def mixed_00010010010 : ℚ := (517/8192:ℚ)

private def form_00010010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010010 mixed_00010010010

private theorem check_00010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010010) (cross:=mixed_00010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010010) (ps:=profiles) box_00010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw19,pw46,pw112] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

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

private def pw220 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw221 := cornerPower qLo qHi (12348775/33554432:ℚ) (2050815292993,2050815293018) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (33320295/33554432:ℚ) (9889630000707,9889630000710) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (27497113/33554432:ℚ) (7293898493290,7293898493308) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (18640231/33554432:ℚ) (3938776064394,3938776064421) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw65,pw220,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (11340503/33554432:ℚ) (1791827972358,1791827972382) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (32312023/33554432:ℚ) (9419529550428,9419529550435) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (26408233/33554432:ℚ) (6841434619866,6841434619887) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (19729111/33554432:ℚ) (4309634944259,4309634944287) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw80,pw220,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw229.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100101 : Fin 3 → ℚ := ![(35647/524288:ℚ), (3084405/8388608:ℚ), (-1186063/2097152:ℚ)]

private def mixed_000100101 : ℚ := (5165/65536:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt46 pt41 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw19,pw64,pw169] (by decide +kernel) (gx:=gap11Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 false check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_omitted (r:=box_000100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100111 : RayRectangle := box_00010011.half false true

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_omitted (r:=box_000100111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_omitted (r:=box_00010110) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111 : RayRectangle := box_0001011.half false true

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def box_0001100 : RayRectangle := box_000110.half false false

private def box_00011000 : RayRectangle := box_0001100.half true false

private def pw230 := cornerPower qLo qHi (12714239/33554432:ℚ) (2147842661101,2147842661126) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (29491455/33554432:ℚ) (8149988578461,8149988578475) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (25034497/33554432:ℚ) (6286013376644,6286013376667) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (25297151/33554432:ℚ) (6390863311432,6390863311454) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw129,pw183,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (4666029/16777216:ℚ) (1315592801104,1315592801125) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (15151789/16777216:ℚ) (8508557300164,8508557300176) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (12111187/16777216:ℚ) (5965889531096,5965889531119) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (10957485/16777216:ℚ) (5090584549865,5090584549891) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw129,pw220,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00011000 : Fin 3 → ℚ := ![(163689/2097152:ℚ), (786927/2097152:ℚ), (-1160059/2097152:ℚ)]

private def mixed_00011000 : ℚ := (12497/131072:ℚ)

private def form_00011000 : CornerBilinear := cornerBilinearOf 1 shift_00011000 mixed_00011000

private theorem check_00011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011000) (cross:=mixed_00011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011000) (ps:=profiles) box_00011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw16,pw74,pw128] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_00011001 : RayRectangle := box_0001100.half true true

private def pw239 := cornerPower qLo qHi (8014079/33554432:ℚ) (1033517248391,1033517248410) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33179903/33554432:ℚ) (9823667560143,9823667560147) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (25540353/33554432:ℚ) (6488517729530,6488517729552) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16402687/33554432:ℚ) (3216165205795,3216165205823) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw80,pw208,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (6050791/33554432:ℚ) (662043582749,662043582765) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (31216615/33554432:ℚ) (8918444292742,8918444292752) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (23309337/33554432:ℚ) (5613416662738,5613416662763) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (18633703/33554432:ℚ) (3936589991455,3936589991483) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw129,pw208,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw248 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011001 : Fin 3 → ℚ := ![(112089/1048576:ℚ), (6900603/16777216:ℚ), (-479165/1048576:ℚ)]

private def mixed_00011001 : ℚ := (45157/262144:ℚ)

private def form_00011001 : CornerBilinear := cornerBilinearOf 1 shift_00011001 mixed_00011001

private theorem check_00011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001) (cross:=mixed_00011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001) (ps:=profiles) box_00011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw248,pw19,pw74,pw127] (by decide +kernel) (gx:=gap17Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_split box_0001100 true check_00011000 check_00011001

private def box_0001101 : RayRectangle := box_000110.half false true

private def pw249 := cornerPower qLo qHi (2061517/16777216:ℚ) (360445309390,360445309401) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (14644429/16777216:ℚ) (8061428399913,8061428399928) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (10521395/16777216:ℚ) (4773234652659,4773234652686) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (10450125/16777216:ℚ) (4722089660551,4722089660578) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw183,pw208,![pw249,pw250,pw251,pw252]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw253 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0001101 : Fin 3 → ℚ := ![(268517/2097152:ℚ), (877673/2097152:ℚ), (-986767/2097152:ℚ)]

private def mixed_0001101 : ℚ := (49561/262144:ℚ)

private def form_0001101 : CornerBilinear := cornerBilinearOf 1 shift_0001101 mixed_0001101

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001101) (cross:=mixed_0001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001101) (ps:=profiles) box_0001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt43 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw253,pw18,pw89,pw64] (by decide +kernel) (gx:=gap24Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 false check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half true true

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

private def pw254 := cornerPower qLo qHi (735093/8388608:ℚ) (210932588870,210932588879) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8075125/8388608:ℚ) (9414205963942,9414205963949) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (5556363/8388608:ℚ) (5205366761298,5205366761324) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3880821/8388608:ℚ) (2947188989958,2947188989985) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw129,pw97,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (1183821/33554432:ℚ) (49876877971,49876877976) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (30543949/33554432:ℚ) (8615775465679,8615775465691) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (19787699/33554432:ℚ) (4329936883515,4329936883543) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (17961037/33554432:ℚ) (3713743295146,3713743295174) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw183,pw97,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw262.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw262 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(511807/2097152:ℚ), (2170111/4194304:ℚ), (-157237/2097152:ℚ)]

private def mixed_00011101 : ℚ := (85603/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw263,pw16,pw169,pw138] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def pw264 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw265 := cornerPower qLo qHi (4531023/33554432:ℚ) (418591217560,418591217572) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (38085455/33554432:ℚ) (12223275747576,12223275747596) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (29023409/33554432:ℚ) (7945935459070,7945935459085) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw264,![pw265,pw266,pw267,pw265]⟩

private def pw268 := cornerPower qLo qHi (220039/16777216:ℚ) (10393253302,10393253306) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (20751481/16777216:ℚ) (14006780455313,14006780455347) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (12802951/16777216:ℚ) (6514931440870,6514931440892) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw208,![pw268,pw269,pw270,pw268]⟩

private def pw271 := cornerPower qLo qHi (264565/8388608:ℚ) (41756264320,41756264325) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (8653173/8388608:ℚ) (10504466248385,10504466248391) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (6026891/8388608:ℚ) (5921133215362,5921133215386) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (2361717/8388608:ℚ) (1341338225557,1341338225578) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw80,pw264,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (1951849/16777216:ℚ) (330530280890,330530280900) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (19019671/16777216:ℚ) (12199827144239,12199827144258) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (10340457/16777216:ℚ) (4643787341008,4643787341035) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (2242455/16777216:ℚ) (411859285575,411859285587) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw80,pw208,![pw275,pw276,pw277,pw278]⟩

private def gap32Cap : ℚ := 4*(pw97.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw279 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw280 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001000 : Fin 3 → ℚ := ![(721541/4194304:ℚ), (7417187/16777216:ℚ), (-740225/4194304:ℚ)]

private def mixed_001000 : ℚ := (9143/1048576:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 1 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw279,pw209,pw46,pw280] (by decide +kernel) (gx:=gap12Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half true true

private def pw281 := cornerPower qLo qHi (6276461/33554432:ℚ) (701603481528,701603481544) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (44055187/33554432:ℚ) (15396333519575,15396333519622) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (23053677/33554432:ℚ) (5516146070400,5516146070426) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw183,![pw281,pw282,pw283,pw281]⟩

private def pw284 := cornerPower qLo qHi (2624553/8388608:ℚ) (1585525229086,1585525229108) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (9958359/8388608:ℚ) (13124305875533,13124305875560) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (4721705/8388608:ℚ) (4021680309391,4021680309419) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (527401/8388608:ℚ) (124620637716,124620637722) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw80,pw183,![pw284,pw285,pw286,pw287]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw247.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw288 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(1488815/4194304:ℚ), (11351565/16777216:ℚ), (-4674603/4194304:ℚ)]

private def mixed_001001 : ℚ := (-758131/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw248,pw288,pw128,pw263] (by decide +kernel) (gx:=gap12Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw289 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw289,pw290,pw289,pw289]⟩

private def pw291 := cornerPower qLo qHi (7495289/16777216:ℚ) (2788506581890,2788506581917) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (17670535/16777216:ℚ) (10856976363403,10856976363412) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (893319/16777216:ℚ) (95766175409,95766175415) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw183,pw183,![pw291,pw292,pw291,pw293]⟩

private def pw294 := cornerPower qLo qHi (7420127/8388608:ℚ) (8232949994504,8232949994518) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (9357089/8388608:ℚ) (11890711271274,11890711271291) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (3225823/8388608:ℚ) (2198681481969,2198681481994) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw183,pw0,![pw294,pw295,pw296,pw296]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw192.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw297 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0011 : Fin 3 → ℚ := ![(163361/2097152:ℚ), (2185351/4194304:ℚ), (-7280275/8388608:ℚ)]

private def mixed_0011 : ℚ := (-978953/4194304:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw297,pw112,pw138] (by decide +kernel) (gx:=gap26Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw298 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw208,pw0,![pw298,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (3124455/16777216:ℚ) (696728477439,696728477455) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (11513063/16777216:ℚ) (5505701272097,5505701272122) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (9458457/16777216:ℚ) (4031841624436,4031841624464) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15707367/16777216:ℚ) (9008322235854,9008322235863) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw208,pw183,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-285389/2097152:ℚ), (4467847/16777216:ℚ), (-5731221/8388608:ℚ)]

private def mixed_01000 : ℚ := (-40829/262144:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw64,pw128,pw305] (by decide +kernel) (gx:=gap30Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw306 := cornerPower qLo qHi (280053/16777216:ℚ) (15232156129,15232156132) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (12862965/16777216:ℚ) (6563400653093,6563400653115) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (8108555/16777216:ℚ) (3158684151010,3158684151038) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw208,pw208,![pw306,pw307,pw308,pw307]⟩

private def shift_010010 : Fin 3 → ℚ := ![(753449/2097152:ℚ), (1120139/2097152:ℚ), (-309489/2097152:ℚ)]

private def mixed_010010 : ℚ := (437761/524288:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt52 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw248,pw46,pw112,pw18] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw309 := cornerPower qLo qHi (886623/33554432:ℚ) (31543646732,31543646736) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (32667809/33554432:ℚ) (9584447220540,9584447220546) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (17663839/33554432:ℚ) (3616818798331,3616818798359) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15890593/33554432:ℚ) (3058480105412,3058480105439) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw183,pw264,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (2381887/16777216:ℚ) (453180053177,453180053189) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (14395329/16777216:ℚ) (7845175919425,7845175919441) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (6576191/16777216:ℚ) (2266332729940,2266332729965) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (10201025/16777216:ℚ) (4544933252646,4544933252673) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw208,pw264,![pw313,pw314,pw315,pw316]⟩

private def gap35Cap : ℚ := 4*(pw97.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010011 : Fin 3 → ℚ := ![(317153/4194304:ℚ), (8136291/16777216:ℚ), (-1443799/4194304:ℚ)]

private def mixed_010011 : ℚ := (-314223/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw279,pw19,pw127,pw128] (by decide +kernel) (gx:=gap30Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw317 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw264,pw0,![pw317,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (9265861/33554432:ℚ) (1300832388557,1300832388578) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (24288571/33554432:ℚ) (5991751564669,5991751564692) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw264,pw264,![pw320,pw321,pw320,pw321]⟩

private def gap36Cap : ℚ := 4*(pw183.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw183 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw322 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-307783/4194304:ℚ), (7511355/16777216:ℚ), (-2107733/4194304:ℚ)]

private def mixed_0101 : ℚ := (-402267/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw46,pw127,pw322] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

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

private def box_01100001 : RayRectangle := box_0110000.half true true

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_omitted (r:=box_01100001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half false true

private def box_01100010 : RayRectangle := box_0110001.half true false

private def pw323 := cornerPower qLo qHi (2710895/33554432:ℚ) (185443245306,185443245314) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (30843537/33554432:ℚ) (8750099900957,8750099900967) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (15293807/33554432:ℚ) (2878435168937,2878435168964) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (18260625/33554432:ℚ) (3812401365924,3812401365952) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw220,pw264,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (2947945/16777216:ℚ) (635382861681,635382861696) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (15926423/16777216:ℚ) (9208252779684,9208252779692) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7142249/16777216:ℚ) (2583219599514,2583219599541) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (7537815/16777216:ℚ) (2813624078164,2813624078191) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw220,pw97,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (8111299/33554432:ℚ) (1053459507732,1053459507751) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (29637437/33554432:ℚ) (8214022039791,8214022039805) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (12305603/33554432:ℚ) (2039463111973,2039463111998) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (17054525/33554432:ℚ) (3421080185901,3421080185929) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw208,pw97,![pw331,pw332,pw333,pw334]⟩

private def gap37Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100010 : Fin 3 → ℚ := ![(44273/2097152:ℚ), (1976921/4194304:ℚ), (-1575433/2097152:ℚ)]

private def mixed_01100010 : ℚ := (-81265/131072:ℚ)

private def form_01100010 : CornerBilinear := cornerBilinearOf 1 shift_01100010 mixed_01100010

private theorem check_01100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100010) (cross:=mixed_01100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100010) (ps:=profiles) box_01100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt68 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw247,pw16,pw238,pw138] (by decide +kernel) (gx:=gap29Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_01100011 : RayRectangle := box_0110001.half true true

private theorem check_01100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011 :=
  adaptiveCornerCheck_omitted (r:=box_01100011) (main:=1) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_split box_0110001 true check_01100010 check_01100011

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 false check_0110000 check_0110001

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

private def pw335 := cornerPower qLo qHi (5791163/16777216:ℚ) (1852763828060,1852763828084) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (15180357/16777216:ℚ) (8533998067745,8533998067757) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (6791749/16777216:ℚ) (2385198743559,2385198743585) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw208,pw208,![pw335,pw336,pw335,pw337]⟩

private def pw338 := cornerPower qLo qHi (1739727/8388608:ℚ) (826303661427,826303661444) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (6648881/8388608:ℚ) (6918497065996,6918497066016) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (2788303/8388608:ℚ) (1745152131252,1745152131275) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (5600305/8388608:ℚ) (5270764364469,5270764364494) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw97,pw264,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (1747413/4194304:ℚ) (2496291380588,2496291380614) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3495467/4194304:ℚ) (7491051306505,7491051306523) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1223125/4194304:ℚ) (1418225881229,1418225881250) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1922603/4194304:ℚ) (2904435896381,2904435896408) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw97,pw208,![pw342,pw343,pw344,pw345]⟩

private def shift_0111000 : Fin 3 → ℚ := ![(-48991/1048576:ℚ), (3811587/8388608:ℚ), (-94623/131072:ℚ)]

private def mixed_0111000 : ℚ := (-50461/131072:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw36,pw253,pw112] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw346 := cornerPower qLo qHi (10632531/16777216:ℚ) (4853393400168,4853393400194) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (14533293/16777216:ℚ) (7964679229375,7964679229391) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (4341075/16777216:ℚ) (1173363798460,1173363798480) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (4047533/16777216:ℚ) (1050119935335,1050119935354) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw97,pw183,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (23854429/33554432:ℚ) (5822893992356,5822893992380) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (26477219/33554432:ℚ) (6869782420393,6869782420413) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (7077213/33554432:ℚ) (848679007174,848679007191) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (9700003/33554432:ℚ) (1398749823731,1398749823752) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw264,pw183,![pw350,pw351,pw352,pw353]⟩

private def gap38Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw208.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw208 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-209801/2097152:ℚ), (7511355/16777216:ℚ), (-774995/1048576:ℚ)]

private def mixed_011101 : ℚ := (-141207/524288:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt70 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw46,pw248,pw89] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def pw354 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw183,pw0,![pw354,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (9888557/16777216:ℚ) (4326266358691,4326266358718) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (6888659/16777216:ℚ) (2439365854980,2439365855006) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (1499949/16777216:ℚ) (217740657191,217740657199) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (15277267/16777216:ℚ) (8620508319116,8620508319127) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw183,pw264,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw362 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-2122645/8388608:ℚ), (7511355/16777216:ℚ), (-2107733/4194304:ℚ)]

private def mixed_100 : ℚ := (-1181819/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt70 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw89,pw361,pw362] (by decide +kernel) (gx:=gap39Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw363 := cornerPower qLo qHi (4878177/4194304:ℚ) (12704857982407,12704857982430) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (3510431/4194304:ℚ) (7541943055548,7541943055566) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (683873/4194304:ℚ) (564351507177,564351507191) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw264,pw0,![pw363,pw364,pw365,pw365]⟩

private def pw366 := cornerPower qLo qHi (6384727/4194304:ℚ) (19463807689904,19463807689994) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2003881/4194304:ℚ) (3101437870413,3101437870440) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (93271/4194304:ℚ) (23999071942,23999071946) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw183,pw0,![pw366,pw367,pw368,pw368]⟩

private def gap40Cap : ℚ := 4*(pw183.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw183 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw369 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def pw370 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_101 : Fin 3 → ℚ := ![(-2122645/8388608:ℚ), (7511355/16777216:ℚ), (-12982339/16777216:ℚ)]

private def mixed_101 : ℚ := (-1541147/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw64,pw370,pw18] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw371 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw372 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw371,pw371,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (32065851/16777216:ℚ) (27918122357308,27918122357504) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (1488581/16777216:ℚ) (215130892732,215130892740) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw373,pw374,pw374,pw374]⟩

private def gap41Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw375 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw376 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-4097347/16777216:ℚ), (11145851/33554432:ℚ), (-20084847/33554432:ℚ)]

private def mixed_11 : ℚ := (-5233209/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw375,pw192,pw370,pw376] (by decide +kernel) (gx:=gap34Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)], ![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(3999944889/8388608000:ℚ), (782582789/2097152000:ℚ), (251666391/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(999999161/2097152000:ℚ), (3190309647/8388608000:ℚ), (1198301709/8388608000:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(812486039/1677721600:ℚ), (306788097/838860800:ℚ), (251659367/1677721600:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)], ![(203133563/419430400:ℚ), (3187625077/8388608000:ℚ), (1138311663/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11001001Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101001Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)],![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)],![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (7521533/8388608:ℚ) (8411992443211,8411992443223) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9255683/8388608:ℚ) (11687115449852,11687115449867) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (453493/1048576:ℚ) (2648665836854,2648665836881) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1119371/1048576:ℚ) (11091031652216,11091031652227) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (977781/1048576:ℚ) (8951240013426,8951240013436) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (22008693/33554432:ℚ) (5125133473580,5125133473606) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (28322955/33554432:ℚ) (7644143011077,7644143011094) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (38785909/33554432:ℚ) (12581496793934,12581496793956) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (3334589/16777216:ℚ) (772444604118,772444604134) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13442627/16777216:ℚ) (7038335238464,7038335238483) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (11723197/16777216:ℚ) (5665820514527,5665820514551) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(249561/8388608:ℚ), (780851/8388608:ℚ), (-3358033/4194304:ℚ)]

private def mixed_0000 : ℚ := (234841/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (3459659/16777216:ℚ) (818865266120,818865266137) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (17511861/16777216:ℚ) (10702862958262,10702862958269) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (16042571/16777216:ℚ) (9314915866691,9314915866698) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (10403457/33554432:ℚ) (1562903306969,1562903306992) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (31539583/33554432:ℚ) (9065131456702,9065131456711) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (27180673/33554432:ℚ) (7161306781305,7161306781324) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18792065/33554432:ℚ) (3989747903127,3989747903155) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1513373/16777216:ℚ) (220837348367,220837348376) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (15263843/16777216:ℚ) (8608505686875,8608505686887) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (14096285/16777216:ℚ) (7588443504891,7588443504908) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5707677/16777216:ℚ) (1810608916245,1810608916269) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(174597/2097152:ℚ), (517479/4194304:ℚ), (-1267583/2097152:ℚ)]

private def mixed_000100 : ℚ := (215747/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw38 := cornerPower qLo qHi (3249869/33554432:ℚ) (247190526339,247190526348) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (34498867/33554432:ℚ) (10449767529865,10449767529872) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (32609997/33554432:ℚ) (9557577747887,9557577747893) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (62259/16777216:ℚ) (1405142923,1405142926) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14742323/16777216:ℚ) (8147006398846,8147006398860) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (14617805/16777216:ℚ) (8038211683144,8038211683158) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (4132045/16777216:ℚ) (1085084045161,1085084045180) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(1233207/4194304:ℚ), (669051/2097152:ℚ), (500443/2097152:ℚ)]

private def mixed_0001010 : ℚ := (518185/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw48,pw49,pw50] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw51 := cornerPower qLo qHi (46781/1048576:ℚ) (72353566025,72353566030) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1067331/1048576:ℚ) (10284968345467,10284968345472) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1029821/1048576:ℚ) (9717997770508,9717997770513) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw51,pw52,pw53,pw51]⟩

private def pw54 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw55 := cornerPower qLo qHi (1340235/33554432:ℚ) (60718450661,60718450666) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (32214197/33554432:ℚ) (9374369600470,9374369600477) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (30700363/33554432:ℚ) (8685810175365,8685810175376) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (5534539/33554432:ℚ) (574777650660,574777650674) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw54,pw31,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (37401/16777216:ℚ) (626524849,626524852) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15766041/16777216:ℚ) (9061714605200,9061714605209) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15691239/16777216:ℚ) (8993666434652,8993666434662) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2059751/16777216:ℚ) (359956034073,359956034084) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw54,pw45,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw63.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw65.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_000101100 : Fin 3 → ℚ := ![(6649699/16777216:ℚ), (431599/1048576:ℚ), (1998419/1048576:ℚ)]

private def mixed_000101100 : ℚ := (21115/8192:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw66,pw49,pw67] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private def pw68 := cornerPower qLo qHi (336345/16777216:ℚ) (20362768467,20362768470) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16965159/16777216:ℚ) (10178132712711,10178132712715) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (16589273/16777216:ℚ) (9823030776075,9823030776079) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw64,![pw68,pw69,pw70,pw68]⟩

private def pw71 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw72 := cornerPower qLo qHi (676411/33554432:ℚ) (20541582681,20541582685) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (32878021/33554432:ℚ) (9682382561009,9682382561014) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (32133691/33554432:ℚ) (9337265292553,9337265292560) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2773563/33554432:ℚ) (192283628249,192283628257) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw71,pw45,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw77 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw64,![pw76,pw77,pw77,pw45]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_00010110100 : Fin 3 → ℚ := ![(2057205/4194304:ℚ), (523777/1048576:ℚ), (1033121/262144:ℚ)]

private def mixed_00010110100 : ℚ := (147891/32768:ℚ)

private def form_00010110100 : CornerBilinear := cornerBilinearOf 0 shift_00010110100 mixed_00010110100

private theorem check_00010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110100) (cross:=mixed_00010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110100) (ps:=profiles) box_00010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw49,pw80] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private def box_000101101010 : RayRectangle := box_00010110101.half false false

private def box_0001011010100 : RayRectangle := box_000101101010.half true false

private def pw81 := cornerPower qLo qHi (293085/33554432:ℚ) (5456931055,5456931059) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33785635/33554432:ℚ) (10109429922350,10109429922354) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33323229/33554432:ℚ) (9891010262580,9891010262583) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw81,pw82,pw83,pw81]⟩

private def pw84 := cornerPower qLo qHi (147059/16777216:ℚ) (5487446622,5487446626) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16630157/16777216:ℚ) (9861428311393,9861428311397) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16399987/16777216:ℚ) (9645978482719,9645978482725) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (671347/16777216:ℚ) (60895115524,60895115529) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw77,pw64,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw77,pw78,![pw76,pw88,pw88,pw64]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw36.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw90 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw90.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011010100 : Fin 3 → ℚ := ![(1255945/2097152:ℚ), (158345/262144:ℚ), (2618123/262144:ℚ)]

private def mixed_0001011010100 : ℚ := (85487/8192:ℚ)

private def form_0001011010100 : CornerBilinear := cornerBilinearOf 0 shift_0001011010100 mixed_0001011010100

private theorem check_0001011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011010100) (cross:=mixed_0001011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011010100) (ps:=profiles) box_0001011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw66,pw49,pw65] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0001011010101 : RayRectangle := box_000101101010.half true true

private def box_00010110101010 : RayRectangle := box_0001011010101.half true false

private def pw91 := cornerPower qLo qHi (61505/16777216:ℚ) (1378266898,1378266901) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16846783/16777216:ℚ) (10065800387822,10065800387825) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16707649/16777216:ℚ) (9934359021654,9934359021657) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw89,![pw91,pw92,pw93,pw91]⟩

private def pw94 := cornerPower qLo qHi (123557/33554432:ℚ) (1387993549,1387993553) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (32891557/33554432:ℚ) (9688701413198,9688701413203) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (33168731/33554432:ℚ) (9818425455456,9818425455461) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (925019/33554432:ℚ) (33736008009,33736008013) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw77,pw89,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw99 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw99.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110101010 : Fin 3 → ℚ := ![(10328583/16777216:ℚ), (324239/524288:ℚ), (1449573/131072:ℚ)]

private def mixed_00010110101010 : ℚ := (23259/2048:ℚ)

private def form_00010110101010 : CornerBilinear := cornerBilinearOf 0 shift_00010110101010 mixed_00010110101010

private theorem check_00010110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110101010) (cross:=mixed_00010110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110101010) (ps:=profiles) box_00010110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw66,pw49,pw79] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00010110101011 : RayRectangle := box_0001011010101.half true true

private def box_000101101010110 : RayRectangle := box_00010110101011.half false false

private theorem check_000101101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010110 :=
  adaptiveCornerCheck_omitted (r:=box_000101101010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(8694593040,8694593044),
    (1112907909340,1112907909388),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101010111 : RayRectangle := box_00010110101011.half false true

private theorem check_000101101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010111 :=
  adaptiveCornerCheck_omitted (r:=box_000101101010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(33302640183,33302640187),
    (1500487660462,1500487660517),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101011 :=
  adaptiveCornerCheck_split box_00010110101011 false check_000101101010110 check_000101101010111

private theorem check_0001011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010101 :=
  adaptiveCornerCheck_split box_0001011010101 true check_00010110101010 check_00010110101011

private theorem check_000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_split box_000101101010 true check_0001011010100 check_0001011010101

private def box_000101101011 : RayRectangle := box_00010110101.half false true

private def pw100 := cornerPower qLo qHi (253083/33554432:ℚ) (4324519174,4324519177) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (32758939/33554432:ℚ) (9626858510910,9626858510915) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (33301349/33554432:ℚ) (9880718815024,9880718815028) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (795493/33554432:ℚ) (26561707920,26561707924) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw77,pw76,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (300765/16777216:ℚ) (17055903153,17055903157) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16029405/16777216:ℚ) (9302802258071,9302802258079) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16476451/16777216:ℚ) (9717357447140,9717357447145) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (747811/16777216:ℚ) (72248644706,72248644711) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw71,pw76,![pw104,pw105,pw106,pw107]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101011 : Fin 3 → ℚ := ![(1430569/4194304:ℚ), (175841/524288:ℚ), (-213389/65536:ℚ)]

private def mixed_000101101011 : ℚ := (-54329/16384:ℚ)

private def form_000101101011 : CornerBilinear := cornerBilinearOf 0 shift_000101101011 mixed_000101101011

private theorem check_000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101011) (cross:=mixed_000101101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101011) (ps:=profiles) box_000101101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt14 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw49,pw49,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 false check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw108 := cornerPower qLo qHi (1466693/33554432:ℚ) (70046277647,70046277653) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (30826821/33554432:ℚ) (8742584860238,8742584860248) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32087739/33554432:ℚ) (9316110889496,9316110889504) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (2727611/33554432:ℚ) (187258892900,187258892908) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw54,pw76,![pw108,pw109,pw110,pw111]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw63.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011 : Fin 3 → ℚ := ![(3198241/16777216:ℚ), (183413/1048576:ℚ), (-1938615/1048576:ℚ)]

private def mixed_0001011011 : ℚ := (-56975/32768:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 0 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt21 pt11 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw49,pw49,pw46] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw112 := cornerPower qLo qHi (1622081/16777216:ℚ) (246502872838,246502872847) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14204993/16777216:ℚ) (7681405613494,7681405613511) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (15155135/16777216:ℚ) (8511535576503,8511535576515) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2572223/16777216:ℚ) (511904164980,511904164994) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw76,![pw112,pw113,pw114,pw115]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(179265/1048576:ℚ), (319683/2097152:ℚ), (-724697/524288:ℚ)]

private def mixed_00010111 : ℚ := (-78179/65536:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt8 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw36,pw36,pw33] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw116 := cornerPower qLo qHi (1743619/8388608:ℚ) (829235461715,829235461732) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (5937923/8388608:ℚ) (5783196050493,5783196050517) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6644989/8388608:ℚ) (6912079347591,6912079347611) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2450685/8388608:ℚ) (1422303319124,1422303319146) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw116,pw117,pw118,pw119]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(73191/524288:ℚ), (231995/2097152:ℚ), (-1311779/2097152:ℚ)]

private def mixed_00011 : ℚ := (3965/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt23 pt3 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw36,pw15,pw121] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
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

private def box_001000000000 : RayRectangle := box_00100000000.half false false

private def box_0010000000000 : RayRectangle := box_001000000000.half true false

private theorem check_0010000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(4572473707,4572473710),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001 : RayRectangle := box_001000000000.half true true

private theorem check_0010000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_split box_001000000000 true check_0010000000000 check_0010000000001

private def box_001000000001 : RayRectangle := box_00100000000.half false true

private def box_0010000000010 : RayRectangle := box_001000000001.half true false

private def box_00100000000100 : RayRectangle := box_0010000000010.half true false

private def pw122 := cornerPower qLo qHi (105281/8388608:ℚ) (9692762224,9692762228) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (8166209/8388608:ℚ) (9583064770635,9583064770641) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8348863/8388608:ℚ) (9925009034011,9925009034015) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (156863/8388608:ℚ) (18235443577,18235443581) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw77,pw89,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (196853/8388608:ℚ) (26135315353,26135315357) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7995637/8388608:ℚ) (9267752001201,9267752001208) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8257291/8388608:ℚ) (9753025176781,9753025176786) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (327435/8388608:ℚ) (58543355574,58543355579) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw71,pw89,![pw126,pw127,pw128,pw129]⟩

private def gap19Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000100 : Fin 3 → ℚ := ![(1430569/4194304:ℚ), (175841/524288:ℚ), (-73755/16384:ℚ)]

private def mixed_00100000000100 : ℚ := (-17841/4096:ℚ)

private def form_00100000000100 : CornerBilinear := cornerBilinearOf 0 shift_00100000000100 mixed_00100000000100

private theorem check_00100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000100) (cross:=mixed_00100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000100) (ps:=profiles) box_00100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw49,pw49,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00100000000101 : RayRectangle := box_0010000000010.half true true

private def pw130 := cornerPower qLo qHi (599459/33554432:ℚ) (16962925461,16962925464) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32581027/33554432:ℚ) (9544123739488,9544123739494) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33479261/33554432:ℚ) (9964515827632,9964515827635) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (449117/33554432:ℚ) (10733626303,10733626307) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw77,pw78,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (978603/33554432:ℚ) (36885473162,36885473166) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31911595/33554432:ℚ) (9235185648628,9235185648636) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33100117/33554432:ℚ) (9786253178281,9786253178285) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1118549/33554432:ℚ) (45588993994,45588993999) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw71,pw78,![pw134,pw135,pw136,pw137]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw99.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000101 : Fin 3 → ℚ := ![(5578035/16777216:ℚ), (21357/65536:ℚ), (-445799/131072:ℚ)]

private def mixed_00100000000101 : ℚ := (-1607/512:ℚ)

private def form_00100000000101 : CornerBilinear := cornerBilinearOf 0 shift_00100000000101 mixed_00100000000101

private theorem check_00100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000101) (cross:=mixed_00100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000101) (ps:=profiles) box_00100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw49,pw49,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0010000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000010 :=
  adaptiveCornerCheck_split box_0010000000010 true check_00100000000100 check_00100000000101

private def box_0010000000011 : RayRectangle := box_001000000001.half true true

private def box_00100000000110 : RayRectangle := box_0010000000011.half false false

private def box_001000000001100 : RayRectangle := box_00100000000110.half true false

private def box_0010000000011000 : RayRectangle := box_001000000001100.half false false

private theorem check_0010000000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000011000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(13717421123,13717421127),
    (1112907909340,1112907909388),
    (585276634656,585276634690)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000011001 : RayRectangle := box_001000000001100.half false true

private def pw138 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (172999/8388608:ℚ) (21296773551,21296773555) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8102855/8388608:ℚ) (9465496716884,9465496716890) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (8346681/8388608:ℚ) (9920898065847,9920898065850) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (154681/8388608:ℚ) (17835042166,17835042170) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw138,pw78,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.1)

private def pw144 := cornerPower qLo qHi (440193/16777216:ℚ) (31192674871,31192674876) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (16168833/16777216:ℚ) (9431380514210,9431380514217) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (16730239/16777216:ℚ) (9955656658098,9955656658101) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (215167/16777216:ℚ) (10030887044,10030887048) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw138,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (786155/33554432:ℚ) (26069219057,26069219061) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32243435/33554432:ℚ) (9387858504764,9387858504771) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (33292565/33554432:ℚ) (9876588296972,9876588296976) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (786709/33554432:ℚ) (26098342190,26098342194) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw148,pw78,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (244285/8388608:ℚ) (36798111245,36798111249) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (8043069/8388608:ℚ) (9355041907026,9355041907033) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (8340931/8388608:ℚ) (9910067865637,9910067865641) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (148931/8388608:ℚ) (16795717085,16795717089) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw148,pw143,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw157.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw157 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw90.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000011001 : Fin 3 → ℚ := ![(5518813/16777216:ℚ), (42103/131072:ℚ), (-376503/131072:ℚ)]

private def mixed_0010000000011001 : ℚ := (-2595/1024:ℚ)

private def form_0010000000011001 : CornerBilinear := cornerBilinearOf 0 shift_0010000000011001 mixed_0010000000011001

private theorem check_0010000000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000011001) (cross:=mixed_0010000000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000011001) (ps:=profiles) box_0010000000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw36,pw49,pw79] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_001000000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001100 :=
  adaptiveCornerCheck_split box_001000000001100 false check_0010000000011000 check_0010000000011001

private def box_001000000001101 : RayRectangle := box_00100000000110.half true true

private theorem check_001000000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001101 :=
  adaptiveCornerCheck_omitted (r:=box_001000000001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(8694593040,8694593044),
    (1112907909340,1112907909388),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000110 :=
  adaptiveCornerCheck_split box_00100000000110 true check_001000000001100 check_001000000001101

private def box_00100000000111 : RayRectangle := box_0010000000011.half false true

private def pw158 := cornerPower qLo qHi (293081/8388608:ℚ) (49111317144,49111317149) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8026329/8388608:ℚ) (9324200523004,9324200523011) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8357671/8388608:ℚ) (9941610018428,9941610018432) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (100135/8388608:ℚ) (8952663846,8952663849) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw148,pw64,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (1372787/33554432:ℚ) (63072418099,63072418105) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31781491/33554432:ℚ) (9175579881353,9175579881362) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33230221/33554432:ℚ) (9847290473515,9847290473519) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (724365/33554432:ℚ) (22897151541,22897151545) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw71,pw64,![pw162,pw163,pw164,pw165]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw90.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000111 : Fin 3 → ℚ := ![(5126817/16777216:ℚ), (77711/262144:ℚ), (-153235/65536:ℚ)]

private def mixed_00100000000111 : ℚ := (-8015/4096:ℚ)

private def form_00100000000111 : CornerBilinear := cornerBilinearOf 0 shift_00100000000111 mixed_00100000000111

private theorem check_00100000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000111) (cross:=mixed_00100000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000111) (ps:=profiles) box_00100000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt28 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw36,pw49,pw65] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0010000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000011 :=
  adaptiveCornerCheck_split box_0010000000011 false check_00100000000110 check_00100000000111

private theorem check_001000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_split box_001000000001 true check_0010000000010 check_0010000000011

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 false check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def box_001000000010 : RayRectangle := box_00100000001.half false false

private theorem check_001000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000011 : RayRectangle := box_00100000001.half false true

private def box_0010000000110 : RayRectangle := box_001000000011.half false false

private theorem check_0010000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000111 : RayRectangle := box_001000000011.half false true

private def box_00100000001110 : RayRectangle := box_0010000000111.half true false

private def box_001000000011100 : RayRectangle := box_00100000001110.half false false

private theorem check_001000000011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(8694593040,8694593044),
    (1112907909340,1112907909388),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000011101 : RayRectangle := box_00100000001110.half false true

private def pw166 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1272117/33554432:ℚ) (55900423871,55900423876) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (31942965/33554432:ℚ) (9249578785692,9249578785699) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (33330891/33554432:ℚ) (9894615085357,9894615085360) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (562891/33554432:ℚ) (15352373174,15352373178) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw166,pw64,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw172 := cornerPower qLo qHi (418797/8388608:ℚ) (86472092049,86472092054) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7955437/8388608:ℚ) (9194007978427,9194007978436) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8363027/8388608:ℚ) (9951709809720,9951709809724) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (39955/8388608:ℚ) (2087030685,2087030689) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw166,pw171,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (889301/16777216:ℚ) (95084366871,95084366877) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (15831509/16777216:ℚ) (9121426744463,9121426744471) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (16674347/16777216:ℚ) (9902992924173,9902992924176) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (159275/16777216:ℚ) (6227285508,6227285511) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw71,pw171,![pw176,pw177,pw178,pw179]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw79.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000011101 : Fin 3 → ℚ := ![(4794219/16777216:ℚ), (17945/65536:ℚ), (-472951/262144:ℚ)]

private def mixed_001000000011101 : ℚ := (-343/256:ℚ)

private def form_001000000011101 : CornerBilinear := cornerBilinearOf 0 shift_001000000011101 mixed_001000000011101

private theorem check_001000000011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000011101) (cross:=mixed_001000000011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000011101) (ps:=profiles) box_001000000011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw36,pw49,pw79] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_00100000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001110 :=
  adaptiveCornerCheck_split box_00100000001110 false check_001000000011100 check_001000000011101

private def box_00100000001111 : RayRectangle := box_0010000000111.half true true

private theorem check_00100000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001111 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(0,0),
    (877914951986,877914952028),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000111 :=
  adaptiveCornerCheck_split box_0010000000111 true check_00100000001110 check_00100000001111

private theorem check_001000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011 :=
  adaptiveCornerCheck_split box_001000000011 false check_0010000000110 check_0010000000111

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_split box_00100000001 false check_001000000010 check_001000000011

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def pw180 := cornerPower qLo qHi (137709/2097152:ℚ) (133510747665,133510747672) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1907181/2097152:ℚ) (8602789976736,8602789976748) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2024979/2097152:ℚ) (9460055727958,9460055727964) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (124435/2097152:ℚ) (113696354347,113696354353) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw54,pw64,![pw180,pw181,pw182,pw183]⟩

private def gap27Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010 : Fin 3 → ℚ := ![(3198241/16777216:ℚ), (183413/1048576:ℚ), (272121/524288:ℚ)]

private def mixed_00100000010 : ℚ := (17303/16384:ℚ)

private def form_00100000010 : CornerBilinear := cornerBilinearOf 0 shift_00100000010 mixed_00100000010

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010) (cross:=mixed_00100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010) (ps:=profiles) box_00100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt34 pt22 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw36,pw49,pw80] (by decide +kernel) (gx:=gap13Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def pw184 := cornerPower qLo qHi (2193043/33554432:ℚ) (132522791549,132522791556) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (31553171/33554432:ℚ) (9071322265725,9071322265734) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33458541/33554432:ℚ) (9954743220195,9954743220198) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (95891/33554432:ℚ) (928751882,928751885) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw71,pw45,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (1526861/16777216:ℚ) (223965028475,223965028484) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15158349/16777216:ℚ) (8514396721779,8514396721791) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16298931/16777216:ℚ) (9551941259982,9551941259987) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (570291/16777216:ℚ) (47020475650,47020475655) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw54,pw45,![pw188,pw189,pw190,pw191]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw79.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011 : Fin 3 → ℚ := ![(263635/1048576:ℚ), (248141/1048576:ℚ), (-373899/262144:ℚ)]

private def mixed_00100000011 : ℚ := (-15061/16384:ℚ)

private def form_00100000011 : CornerBilinear := cornerBilinearOf 0 shift_00100000011 mixed_00100000011

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011) (cross:=mixed_00100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011) (ps:=profiles) box_00100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt39 pt38 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw36,pw49,pw65] (by decide +kernel) (gx:=gap13Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private theorem check_00100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private def box_001000001010 : RayRectangle := box_00100000101.half true false

private theorem check_001000001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001010 :=
  adaptiveCornerCheck_omitted (r:=box_001000001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001011 : RayRectangle := box_00100000101.half true true

private theorem check_001000001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001011 :=
  adaptiveCornerCheck_omitted (r:=box_001000001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (1316872427980,1316872428031),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_split box_00100000101 true check_001000001010 check_001000001011

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private def box_001000001100 : RayRectangle := box_00100000110.half true false

private def box_0010000011000 : RayRectangle := box_001000001100.half false false

private theorem check_0010000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011001 : RayRectangle := box_001000001100.half false true

private def pw192 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1202799/16777216:ℚ) (153450349304,153450349311) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15620719/16777216:ℚ) (8929687171791,8929687171801) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (16622993/16777216:ℚ) (9854696013645,9854696013649) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (107921/16777216:ℚ) (3360269397,3360269400) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw192,pw45,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw198 := cornerPower qLo qHi (3259349/33554432:ℚ) (248334361704,248334361713) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (31046613/33554432:ℚ) (8841587281629,8841587281639) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (33440811/33554432:ℚ) (9946383659233,9946383659237) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (637909/33554432:ℚ) (18719469803,18719469807) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw192,pw197,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2619993/33554432:ℚ) (175684585365,175684585372) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (30931545/33554432:ℚ) (8789705093499,8789705093510) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33031591/33554432:ℚ) (9754161076168,9754161076173) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (525735/33554432:ℚ) (13777474907,13777474911) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw202,pw45,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (3479135/33554432:ℚ) (275394531203,275394531213) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (30742111/33554432:ℚ) (8704538294156,8704538294168) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33221025/33554432:ℚ) (9842971641434,9842971641438) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (333407/33554432:ℚ) (6693857236,6693857239) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw202,pw197,![pw207,pw208,pw209,pw210]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw15.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw65.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011001 : Fin 3 → ℚ := ![(4065953/16777216:ℚ), (58531/262144:ℚ), (-161883/131072:ℚ)]

private def mixed_0010000011001 : ℚ := (-5391/8192:ℚ)

private def form_0010000011001 : CornerBilinear := cornerBilinearOf 0 shift_0010000011001 mixed_0010000011001

private theorem check_0010000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011001) (cross:=mixed_0010000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011001) (ps:=profiles) box_0010000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw49,pw79] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_001000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001100 :=
  adaptiveCornerCheck_split box_001000001100 false check_0010000011000 check_0010000011001

private def box_001000001101 : RayRectangle := box_00100000110.half true true

private theorem check_001000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001101 :=
  adaptiveCornerCheck_omitted (r:=box_001000001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_split box_00100000110 true check_001000001100 check_001000001101

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def pw211 := cornerPower qLo qHi (4353989/33554432:ℚ) (392967010164,392967010175) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (30568389/33554432:ℚ) (8626704731650,8626704731662) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33394747/33554432:ℚ) (9924676949201,9924676949204) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1208261/33554432:ℚ) (51518754630,51518754635) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw202,pw31,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (4804729/33554432:ℚ) (459370684412,459370684425) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (29970553/33554432:ℚ) (8360831100361,8360831100374) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32944007/33554432:ℚ) (9713200397932,9713200397937) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (610425/33554432:ℚ) (17457372918,17457372922) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw54,pw31,![pw215,pw216,pw217,pw218]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw63.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw65.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00100000111 : Fin 3 → ℚ := ![(3806397/16777216:ℚ), (53785/262144:ℚ), (-1178739/1048576:ℚ)]

private def mixed_00100000111 : ℚ := (-17011/32768:ℚ)

private def form_00100000111 : CornerBilinear := cornerBilinearOf 0 shift_00100000111 mixed_00100000111

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000111) (cross:=mixed_00100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000111) (ps:=profiles) box_00100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt40 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw17,pw49,pw65] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw220 := cornerPower qLo qHi (4840453/33554432:ℚ) (464795886213,464795886226) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (27909125/33554432:ℚ) (7467877440321,7467877440339) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (30811131/33554432:ℚ) (8735533248526,8735533248537) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3548155/33554432:ℚ) (284103841865,284103841875) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw45,![pw220,pw221,pw222,pw223]⟩

private def gap33Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010 : Fin 3 → ℚ := ![(179265/1048576:ℚ), (319683/2097152:ℚ), (-603287/1048576:ℚ)]

private def mixed_001000010 : ℚ := (-4631/65536:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt40 pt23 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw17,pw49,pw219] (by decide +kernel) (gx:=gap15Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw224 := cornerPower qLo qHi (3321335/16777216:ℚ) (767584052745,767584052762) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (13807095/16777216:ℚ) (7343182201433,7343182201451) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (15553033/16777216:ℚ) (8868437751330,8868437751340) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (872969/16777216:ℚ) (92331573334,92331573340) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw224,pw225,pw226,pw227]⟩

private def shift_001000011 : Fin 3 → ℚ := ![(1662927/8388608:ℚ), (361631/2097152:ℚ), (-1060901/1048576:ℚ)]

private def mixed_001000011 : ℚ := (-25605/65536:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 0 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw15,pw49,pw46] (by decide +kernel) (gx:=gap15Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half false false

private def box_00100010000 : RayRectangle := box_0010001000.half true false

private theorem check_00100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010000 :=
  adaptiveCornerCheck_omitted (r:=box_00100010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(446386514298,446386514310),
    (2504042796019,2504042796085),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010001 : RayRectangle := box_0010001000.half true true

private theorem check_00100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010001 :=
  adaptiveCornerCheck_omitted (r:=box_00100010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(799522910413,799522910430),
    (3376097236044,3376097236114),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_split box_0010001000 true check_00100010000 check_00100010001

private def box_0010001001 : RayRectangle := box_001000100.half false true

private def box_00100010010 : RayRectangle := box_0010001001.half true false

private theorem check_00100010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(299723761657,299723761667),
    (1975308641971,1975308642033),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010011 : RayRectangle := box_0010001001.half true true

private theorem check_00100010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010011 :=
  adaptiveCornerCheck_omitted (r:=box_00100010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(613537095697,613537095711),
    (2962962962958,2962962963027),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_split box_0010001001 true check_00100010010 check_00100010011

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 false check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def box_0010001010 : RayRectangle := box_001000101.half true false

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private theorem check_0010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_omitted (r:=box_0010001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half true false

private def pw228 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw229 := cornerPower qLo qHi (1649711/8388608:ℚ) (759572910177,759572910194) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7416879/8388608:ℚ) (8227238844822,8227238844836) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (8311761/8388608:ℚ) (9855193078109,9855193078113) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (601135/8388608:ℚ) (153343396145,153343396153) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw54,pw228,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw234 := cornerPower qLo qHi (5717219/33554432:ℚ) (605136285840,605136285854) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (28785891/33554432:ℚ) (7843117214011,7843117214027) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (32031517/33554432:ℚ) (9290252698266,9290252698274) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (574237/33554432:ℚ) (15845727314,15845727318) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw233,pw31,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (941347/4194304:ℚ) (936486944590,936486944608) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3562787/4194304:ℚ) (7721001472072,7721001472089) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4039389/4194304:ℚ) (9420956846618,9420956846624) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (154915/4194304:ℚ) (53633473391,53633473396) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw233,pw228,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw242.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001100 : Fin 3 → ℚ := ![(3330233/16777216:ℚ), (87485/524288:ℚ), (-1017727/1048576:ℚ)]

private def mixed_0010001100 : ℚ := (-9721/32768:ℚ)

private def form_0010001100 : CornerBilinear := cornerBilinearOf 0 shift_0010001100 mixed_0010001100

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001100) (cross:=mixed_0010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001100) (ps:=profiles) box_0010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw15,pw49,pw80] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0010001101 : RayRectangle := box_001000110.half true true

private theorem check_0010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 true check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw243 := cornerPower qLo qHi (1171055/4194304:ℚ) (1323731299531,1323731299552) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3530351/4194304:ℚ) (7609887001619,7609887001636) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (4071825/4194304:ℚ) (9541139913276,9541139913282) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (384623/4194304:ℚ) (226675109483,226675109492) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw233,pw13,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (2580941/8388608:ℚ) (1543970350070,1543970350092) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (6775245/8388608:ℚ) (7128056256731,7128056256750) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (7904819/8388608:ℚ) (9101462515357,9101462515366) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (483789/8388608:ℚ) (108687028246,108687028253) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw247,pw248,pw249,pw250]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(95897/524288:ℚ), (76499/524288:ℚ), (-971209/1048576:ℚ)]

private def mixed_001000111 : ℚ := (-29873/131072:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt48 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw63,pw49,pw80] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def pw251 := cornerPower qLo qHi (3730925/16777216:ℚ) (922938219297,922938219314) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (16313837/16777216:ℚ) (9565790590102,9565790590108) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (17240595/16777216:ℚ) (10441282287437,10441282287443) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw251,pw252,pw253,pw251]⟩

private def pw254 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw255 := cornerPower qLo qHi (11197725/33554432:ℚ) (1756204250728,1756204250752) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (32169245/33554432:ℚ) (9353645034061,9353645034068) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (34939619/33554432:ℚ) (10662156537644,10662156537652) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw254,![pw255,pw256,pw257,pw255]⟩

private def pw258 := cornerPower qLo qHi (7924203/33554432:ℚ) (1015206852418,1015206852437) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (32041451/33554432:ℚ) (9294819714523,9294819714531) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (34018837/33554432:ℚ) (10220250622275,10220250622279) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (6875627/33554432:ℚ) (810685203596,810685203613) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw77,pw13,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (11671079/33554432:ℚ) (1875316476369,1875316476393) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31594023/33554432:ℚ) (9089944178843,9089944178852) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (34466265/33554432:ℚ) (10434120029867,10434120029873) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (10622503/33554432:ℚ) (1615380107535,1615380107558) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw77,pw254,![pw262,pw263,pw264,pw265]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010000 : Fin 3 → ℚ := ![(673971/4194304:ℚ), (83937/524288:ℚ), (-1990755/2097152:ℚ)]

private def mixed_0010010000 : ℚ := (-11001/65536:ℚ)

private def form_0010010000 : CornerBilinear := cornerBilinearOf 0 shift_0010010000 mixed_0010010000

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000) (cross:=mixed_0010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000) (ps:=profiles) box_0010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw266,pw49,pw48,pw50] (by decide +kernel) (gx:=gap8Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_0010010001 : RayRectangle := box_001001000.half false true

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1223172958066,1223172958086),
    (3756064194031,3756064194101),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def pw267 := cornerPower qLo qHi (7494369/16777216:ℚ) (2787964113398,2787964113425) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (15882977/16777216:ℚ) (9168471294017,9168471294025) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (17671455/16777216:ℚ) (10857872290405,10857872290414) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw267,pw268,pw269,pw267]⟩

private def pw270 := cornerPower qLo qHi (6072989/16777216:ℚ) (1997691711845,1997691711869) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (15510173/16777216:ℚ) (8829734016948,8829734016958) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16995683/16777216:ℚ) (10207172874825,10207172874829) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (5024413/16777216:ℚ) (1479308831117,1479308831139) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw71,pw254,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (15952319/33554432:ℚ) (3077331589669,3077331589696) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (30632383/33554432:ℚ) (8655346273352,8655346273363) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (34379329/33554432:ℚ) (10392436966906,10392436966912) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (13855167/33554432:ℚ) (2461248553748,2461248553774) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw71,pw3,![pw274,pw275,pw276,pw277]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw266.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw266 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001001001 : Fin 3 → ℚ := ![(1258113/8388608:ℚ), (146307/1048576:ℚ), (-1939109/2097152:ℚ)]

private def mixed_001001001 : ℚ := (-479/4096:ℚ)

private def form_001001001 : CornerBilinear := cornerBilinearOf 0 shift_001001001 mixed_001001001

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001) (cross:=mixed_001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001) (ps:=profiles) box_001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw36,pw48,pw278] (by decide +kernel) (gx:=gap6Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private def box_001001100 : RayRectangle := box_00100110.half true false

private theorem check_001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_omitted (r:=box_001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001101 : RayRectangle := box_00100110.half true true

private theorem check_001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_omitted (r:=box_001001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 true check_001001100 check_001001101

private def box_00100111 : RayRectangle := box_0010011.half false true

private def box_001001110 : RayRectangle := box_00100111.half true false

private theorem check_001001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_omitted (r:=box_001001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001111 : RayRectangle := box_00100111.half true true

private theorem check_001001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_omitted (r:=box_001001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 true check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw279 := cornerPower qLo qHi (3555599/8388608:ℚ) (2565442209324,2565442209350) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (5652751/8388608:ℚ) (5349211967118,5349211967144) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (6930161/8388608:ℚ) (7388100377686,7388100377704) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (638705/8388608:ℚ) (168808553196,168808553203) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw279,pw280,pw281,pw282]⟩

private def gap40Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010 : Fin 3 → ℚ := ![(73191/524288:ℚ), (231995/2097152:ℚ), (-847563/1048576:ℚ)]

private def mixed_001010 : ℚ := (-84159/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt53 pt24 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw63,pw36,pw120] (by decide +kernel) (gx:=gap17Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw283 := cornerPower qLo qHi (2232507/4194304:ℚ) (3680704527882,3680704527909) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (3281083/4194304:ℚ) (6776030289070,6776030289091) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4058949/4194304:ℚ) (9493363990604,9493363990610) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1183931/4194304:ℚ) (1346874040755,1346874040776) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (21880983/33554432:ℚ) (5078077308929,5078077308955) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (28450665/33554432:ℚ) (7698845383092,7698845383109) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (5103767/33554432:ℚ) (505503389033,505503389047) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw287,pw287,pw288,pw289]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_001011 : Fin 3 → ℚ := ![(2660733/16777216:ℚ), (417967/4194304:ℚ), (-3708873/4194304:ℚ)]

private def mixed_001011 : ℚ := (-122295/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw242,pw36,pw120] (by decide +kernel) (gx:=gap17Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw291 := cornerPower qLo qHi (22673181/33554432:ℚ) (5372544814367,5372544814392) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (31061789/33554432:ℚ) (8848438288478,8848438288488) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (36047075/33554432:ℚ) (11202739893848,11202739893859) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw291,pw292,pw293,pw291]⟩

private def pw294 := cornerPower qLo qHi (11829395/16777216:ℚ) (5747384755368,5747384755393) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (14975123/16777216:ℚ) (8351854056001,8351854056015) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (17530733/16777216:ℚ) (10721149914666,10721149914674) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (10780819/16777216:ℚ) (4961113907204,4961113907231) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw71,pw22,![pw294,pw295,pw296,pw297]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw298 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(611241/4194304:ℚ), (129051/1048576:ℚ), (-3842587/4194304:ℚ)]

private def mixed_00110000 : ℚ := (-5507/65536:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw36,pw35,pw298] (by decide +kernel) (gx:=gap6Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_00110001 : RayRectangle := box_0011000.half false true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (5634096291049,5634096291111),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw299 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw299,pw299,pw300,pw299]⟩

private def pw301 := cornerPower qLo qHi (12324247/16777216:ℚ) (6133088230077,6133088230100) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (14421399/16777216:ℚ) (7867706430074,7867706430090) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (17035881/16777216:ℚ) (10245463328932,10245463328936) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (10227095/16777216:ℚ) (4563356581643,4563356581670) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw54,pw22,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (32480663/33554432:ℚ) (9497567637138,9497567637144) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (28286359/33554432:ℚ) (7628494296649,7628494296666) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (34628201/33554432:ℚ) (10511927270167,10511927270174) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw54,pw0,![pw305,pw306,pw307,pw306]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(3044997/16777216:ℚ), (37497/262144:ℚ), (-2026759/2097152:ℚ)]

private def mixed_0011001 : ℚ := (-59379/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw17,pw35,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_omitted (r:=box_0011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_omitted (r:=box_0011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def pw308 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw309 := cornerPower qLo qHi (19859099/33554432:ℚ) (4354726016711,4354726016738) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (24053403/33554432:ℚ) (5900062872042,5900062872065) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (30472549/33554432:ℚ) (8583875570121,8583875570133) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7276187/33554432:ℚ) (886806608890,886806608908) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw308,pw3,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (35354327/33554432:ℚ) (10863432029941,10863432029950) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (22771415/33554432:ℚ) (5409484915086,5409484915112) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (31754537/33554432:ℚ) (9163249011515,9163249011523) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw308,pw0,![pw313,pw314,pw315,pw314]⟩

private def pw316 := cornerPower qLo qHi (18725705/16777216:ℚ) (11902321762340,11902321762357) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (10337097/16777216:ℚ) (4641395955566,4641395955593) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (14828727/16777216:ℚ) (8222816698184,8222816698198) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw316,pw317,pw318,pw317]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111 : Fin 3 → ℚ := ![(167495/1048576:ℚ), (150467/2097152:ℚ), (-7482615/8388608:ℚ)]

private def mixed_001111 : ℚ := (-75199/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt70 pt63 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw121,pw36,pw298] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw319 := cornerPower qLo qHi (14510707/33554432:ℚ) (2648356598080,2648356598106) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (19043725/33554432:ℚ) (4074763528751,4074763528778) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (48065139/33554432:ℚ) (17675896097188,17675896097259) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw319,pw320,pw319,pw321]⟩

private def pw322 := cornerPower qLo qHi (14893107/33554432:ℚ) (2759823867161,2759823867187) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (18661325/33554432:ℚ) (3945843008087,3945843008115) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw322,pw322,pw323,pw323]⟩

private def gap46Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw324 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1884109/16777216:ℚ), (469977/8388608:ℚ), (-6313299/8388608:ℚ)]

private def mixed_010 : ℚ := (-420645/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt24 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw63,pw242,pw324] (by decide +kernel) (gx:=gap18Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw325 := cornerPower qLo qHi (10871277/33554432:ℚ) (1675750921394,1675750921418) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (19259885/33554432:ℚ) (4148313413914,4148313413942) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (22683155/33554432:ℚ) (5376291194295,5376291194320) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (14294547/33554432:ℚ) (2586100495138,2586100495164) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw76,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (25994699/33554432:ℚ) (6672413863662,6672413863683) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (17606091/33554432:ℚ) (3598095518308,3598095518335) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (24336949/33554432:ℚ) (6010678120784,6010678120808) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (828875/33554432:ℚ) (28349919025,28349919029) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw329,pw330,pw331,pw332]⟩

private def gap47Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw333 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(1004569/8388608:ℚ), (297503/4194304:ℚ), (-6951729/8388608:ℚ)]

private def mixed_01100 : ℚ := (-216915/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt63 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw333,pw121,pw63,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw334 := cornerPower qLo qHi (20854041/16777216:ℚ) (14116659059140,14116659059176) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (8271129/16777216:ℚ) (3259647832174,3259647832202) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (12700391/16777216:ℚ) (6432408080239,6432408080261) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw334,pw335,pw336,pw335]⟩

private def pw337 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw338 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(631285/4194304:ℚ), (27943/524288:ℚ), (-7467731/8388608:ℚ)]

private def mixed_01101 : ℚ := (-35739/524288:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt71 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw337,pw290,pw15,pw338] (by decide +kernel) (gx:=gap2Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw339 := cornerPower qLo qHi (46061535/33554432:ℚ) (16522381167132,16522381167191) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (12507103/33554432:ℚ) (2092646662446,2092646662471) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (21047329/33554432:ℚ) (4774866637181,4774866637208) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw339,pw340,pw341,pw340]⟩

private def gap48Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw342 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw343 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1884109/16777216:ℚ), (86237/2097152:ℚ), (-3597803/4194304:ℚ)]

private def mixed_0111 : ℚ := (-331623/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw342,pw343,pw333,pw37] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw344 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw345 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw344,pw344,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw346,pw347,pw347,pw347]⟩

private def gap50Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw348 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(500901/8388608:ℚ), (-545121/16777216:ℚ), (-13508905/16777216:ℚ)]

private def mixed_1 : ℚ := (-2785625/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw343,pw290,pw348] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10101001Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)], ![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(3999944889/8388608000:ℚ), (782582789/2097152000:ℚ), (251666391/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(999999161/2097152000:ℚ), (3190309647/8388608000:ℚ), (1198301709/8388608000:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(812486039/1677721600:ℚ), (306788097/838860800:ℚ), (251659367/1677721600:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)], ![(203133563/419430400:ℚ), (3187625077/8388608000:ℚ), (1138311663/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001001Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101001Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

