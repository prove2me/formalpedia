-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p06
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:56:05.393894+00:00
-- url     : https://prove2.me/submissions/d48477bb-5377-4ec2-bdea-f09b1c8449e1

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

namespace HlawkaExplicitHighZeroBox11001101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3965348441/8388608000:ℚ), (801014413/2097152000:ℚ), (1219201907/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(247836271/524288000:ℚ), (3310462831/8388608000:ℚ), (1112764833/8388608000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)],![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)],![(497319787/1048576000:ℚ), (3190854087/8388608000:ℚ), (1219195617/8388608000:ℚ)]⟩,
  ⟨![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)]⟩,
  ⟨![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(813399703/1677721600:ℚ), (3182887477/8388608000:ℚ), (142340251/1048576000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(20332571/41943040:ℚ), (3209495437/8388608000:ℚ), (1112598363/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (31150769/33554432:ℚ) (8888646534580,8888646534590) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33247921/33554432:ℚ) (9855605113039,9855605113043) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33860943/33554432:ℚ) (10145168530915,10145168530919) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (15317789/16777216:ℚ) (8656777165057,8656777165069) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16366365/16777216:ℚ) (9614653938871,9614653938877) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16663779/16777216:ℚ) (9893046913759,9893046913763) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (15842077/16777216:ℚ) (9131079182759,9131079182768) (by decide +kernel)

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

private def shift_00000000000 : Fin 3 → ℚ := ![(9757/524288:ℚ), (4098643/16777216:ℚ), (-387153/524288:ℚ)]

private def mixed_00000000000 : ℚ := (11/8192:ℚ)

private def form_00000000000 : CornerBilinear := cornerBilinearOf 1 shift_00000000000 mixed_00000000000

private theorem check_00000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000000) (cross:=mixed_00000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000000) (ps:=profiles) box_00000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00000000001 : RayRectangle := box_0000000000.half true true

private def pw21 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw22 := cornerPower qLo qHi (29332193/33554432:ℚ) (8080341173160,8080341173175) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33526497/33554432:ℚ) (9986807958756,9986807958759) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33582367/33554432:ℚ) (10013198467298,10013198467301) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (3602143/4194304:ℚ) (7856617954812,7856617954828) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4126431/4194304:ℚ) (9744735105119,9744735105124) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (4131105/4194304:ℚ) (9762235465111,9762235465116) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3733215/4194304:ℚ) (8314526200740,8314526200754) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw21,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000000001 : Fin 3 → ℚ := ![(11227/524288:ℚ), (4231393/16777216:ℚ), (-47841/65536:ℚ)]

private def mixed_00000000001 : ℚ := (71/16384:ℚ)

private def form_00000000001 : CornerBilinear := cornerBilinearOf 1 shift_00000000001 mixed_00000000001

private theorem check_00000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000001) (cross:=mixed_00000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000001) (ps:=profiles) box_00000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000000 :=
  adaptiveCornerCheck_split box_0000000000 true check_00000000000 check_00000000001

private def box_0000000001 : RayRectangle := box_000000000.half false true

private def pw30 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw30,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (28302101/33554432:ℚ) (7635224239193,7635224239209) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32496405/33554432:ℚ) (9504864361877,9504864361883) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (32515307/33554432:ℚ) (9513628540652,9513628540658) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (30399253/33554432:ℚ) (8551174033815,8551174033827) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw21,![pw33,pw34,pw35,pw36]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000001 : Fin 3 → ℚ := ![(2649/131072:ℚ), (1042787/4194304:ℚ), (-1539545/2097152:ℚ)]

private def mixed_0000000001 : ℚ := (193/65536:ℚ)

private def form_0000000001 : CornerBilinear := cornerBilinearOf 1 shift_0000000001 mixed_0000000001

private theorem check_0000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000001) (cross:=mixed_0000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000001) (ps:=profiles) box_0000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw20,pw20] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw38 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7268667/8388608:ℚ) (7968189555114,7968189555129) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8317243/8388608:ℚ) (9865497268511,9865497268515) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8328901/8388608:ℚ) (9887423328898,9887423328902) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7399739/8388608:ℚ) (8197124807503,8197124807517) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw38,pw21,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (14083857/16777216:ℚ) (7577842275022,7577842275039) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (16705297/16777216:ℚ) (9932142546155,9932142546158) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16586991/16777216:ℚ) (9820889191114,9820889191118) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (14346001/16777216:ℚ) (7802610403672,7802610403688) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw38,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (27910247/33554432:ℚ) (7468353287957,7468353287975) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33153127/33554432:ℚ) (9811105504706,9811105504711) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (32907161/33554432:ℚ) (9695987533294,9695987533299) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (28958823/33554432:ℚ) (7917928165310,7917928165325) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw53.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0000000010010 : Fin 3 → ℚ := ![(777/32768:ℚ), (1083427/4194304:ℚ), (-379075/524288:ℚ)]

private def mixed_0000000010010 : ℚ := (57/8192:ℚ)

private def form_0000000010010 : CornerBilinear := cornerBilinearOf 1 shift_0000000010010 mixed_0000000010010

private theorem check_0000000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000010010) (cross:=mixed_0000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000010010) (ps:=profiles) box_0000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw19,pw19,pw54] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw56 := cornerPower qLo qHi (13502489/16777216:ℚ) (7088076975944,7088076975963) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16648217/16777216:ℚ) (9878407546105,9878407546109) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16381927/16777216:ℚ) (9629147882728,9629147882733) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (14026777/16777216:ℚ) (7529222660783,7529222660801) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (13245099/16777216:ℚ) (6875120598944,6875120598965) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16390827/16777216:ℚ) (9637440676532,9637440676537) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16115029/16777216:ℚ) (9381686159000,9381686159007) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (14293675/16777216:ℚ) (7757551377098,7757551377114) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw64.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000000110 : Fin 3 → ℚ := ![(12927/524288:ℚ), (4371845/16777216:ℚ), (-755437/1048576:ℚ)]

private def mixed_00000000110 : ℚ := (263/32768:ℚ)

private def form_00000000110 : CornerBilinear := cornerBilinearOf 1 shift_00000000110 mixed_00000000110

private theorem check_00000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000110) (cross:=mixed_00000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000110) (ps:=profiles) box_00000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw19,pw19,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00000000111 : RayRectangle := box_0000000011.half true true

private def box_000000001110 : RayRectangle := box_00000000111.half false false

private def box_0000000011100 : RayRectangle := box_000000001110.half true false

private def pw65 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw66 := cornerPower qLo qHi (6525351/8388608:ℚ) (6715877168934,6715877168955) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (8360359/8388608:ℚ) (9946678297933,9946678297936) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8154713/8388608:ℚ) (9561691509556,9561691509562) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6787495/8388608:ℚ) (7148493896528,7148493896547) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw65,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (13373793/16777216:ℚ) (6981298272092,6981298272112) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16519521/16777216:ℚ) (9757648643786,9757648643790) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16248479/16777216:ℚ) (9505120725788,9505120725795) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (14160225/16777216:ℚ) (7643071477639,7643071477656) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw55,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (25844103/33554432:ℚ) (6611250197626,6611250197647) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33184135/33554432:ℚ) (9825653560840,9825653560844) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (32351865/33554432:ℚ) (9437944975832,9437944975839) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (27416967/33554432:ℚ) (7260231609639,7260231609658) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw70,pw65,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw80.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000011100 : Fin 3 → ℚ := ![(3559/131072:ℚ), (2238829/8388608:ℚ), (-93411/131072:ℚ)]

private def mixed_0000000011100 : ℚ := (91/8192:ℚ)

private def form_0000000011100 : CornerBilinear := cornerBilinearOf 1 shift_0000000011100 mixed_0000000011100

private theorem check_0000000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000011100) (cross:=mixed_0000000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000011100) (ps:=profiles) box_0000000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw19,pw29] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def pw81 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw82 := cornerPower qLo qHi (12471203/16777216:ℚ) (6249402944157,6249402944180) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16665507/16777216:ℚ) (9894672958431,9894672958434) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16102493/16777216:ℚ) (9370121603353,9370121603360) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (13257635/16777216:ℚ) (6885436882652,6885436882672) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw70,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (6171305/8388608:ℚ) (6147578304870,6147578304893) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (8268457/8388608:ℚ) (9773936912045,9773936912050) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7984471/8388608:ℚ) (9247246967366,9247246967374) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (6695593/8388608:ℚ) (6995694218489,6995694218509) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw81,![pw86,pw87,pw88,pw89]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw90.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001111 : Fin 3 → ℚ := ![(3691/131072:ℚ), (1129245/4194304:ℚ), (-372141/524288:ℚ)]

private def mixed_000000001111 : ℚ := (101/8192:ℚ)

private def form_000000001111 : CornerBilinear := cornerBilinearOf 1 shift_000000001111 mixed_000000001111

private theorem check_000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001111) (cross:=mixed_000000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001111) (ps:=profiles) box_000000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw16,pw29] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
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

private def pw91 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw21,pw0,![pw91,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (1478535/2097152:ℚ) (5746526157860,5746526157884) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2002823/2097152:ℚ) (9296528765761,9296528765768) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1929337/2097152:ℚ) (8761728270452,8761728270463) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1740679/2097152:ℚ) (7443183945115,7443183945133) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw21,pw81,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw90.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12673/524288:ℚ), (2167941/8388608:ℚ), (-1518957/2097152:ℚ)]

private def mixed_00000001 : ℚ := (905/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw19,pw99] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def box_000000100100 : RayRectangle := box_00000010010.half false false

private theorem check_000000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100100 :=
  adaptiveCornerCheck_omitted (r:=box_000000100100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(6443323155001,6443323155023),
    (8756226075852,8756226075877),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100101 : RayRectangle := box_00000010010.half false true

private def box_0000001001010 : RayRectangle := box_000000100101.half true false

private def pw100 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw101 := cornerPower qLo qHi (12021287/16777216:ℚ) (5895853374471,5895853374495) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16739879/16777216:ℚ) (9964750281609,9964750281613) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16028121/16777216:ℚ) (9301621202785,9301621202793) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (12807719/16777216:ℚ) (6518777379102,6518777379123) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw70,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (1486595/2097152:ℚ) (5796256241032,5796256241056) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2076419/2097152:ℚ) (9843760118949,9843760118953) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1986813/2097152:ℚ) (9179019836944,9179019836953) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1617667/2097152:ℚ) (6626894960506,6626894960527) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw100,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw109.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001010 : Fin 3 → ℚ := ![(4063/131072:ℚ), (1157139/4194304:ℚ), (-91873/131072:ℚ)]

private def mixed_0000001001010 : ℚ := (33/2048:ℚ)

private def form_0000001001010 : CornerBilinear := cornerBilinearOf 1 shift_0000001001010 mixed_0000001001010

private theorem check_0000001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001010) (cross:=mixed_0000001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001010) (ps:=profiles) box_0000001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw16,pw64] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0000001001011 : RayRectangle := box_000000100101.half true true

private theorem check_0000001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001011 :=
  adaptiveCornerCheck_omitted (r:=box_0000001001011) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(6443323155001,6443323155023),
    (8655380965571,8655380965596),
    (8347703019937,8347703019968)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100101 :=
  adaptiveCornerCheck_split box_000000100101 true check_0000001001010 check_0000001001011

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_split box_00000010010 false check_000000100100 check_000000100101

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

private def pw110 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw111 := cornerPower qLo qHi (11443897/16777216:ℚ) (5453369070964,5453369070990) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16686777/16777216:ℚ) (9914696064805,9914696064809) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (15819079/16777216:ℚ) (9110078443915,9110078443924) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (12492473/16777216:ℚ) (6266304753441,6266304753464) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (12085437/16777216:ℚ) (5945797932586,5945797932609) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16279741/16777216:ℚ) (9534122524371,9534122524377) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (15701827/16777216:ℚ) (9003286946036,9003286946045) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (13658301/16777216:ℚ) (7218152468243,7218152468262) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw115,pw81,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (22374033/33554432:ℚ) (5260629265471,5260629265497) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32859793/33554432:ℚ) (9673875801667,9673875801672) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31103343/33554432:ℚ) (8867207319532,8867207319542) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (25519761/33554432:ℚ) (6480228127429,6480228127451) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw115,pw110,![pw120,pw121,pw122,pw123]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw54.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw124.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011000 : Fin 3 → ℚ := ![(8481/262144:ℚ), (584193/2097152:ℚ), (-182825/262144:ℚ)]

private def mixed_00000011000 : ℚ := (585/32768:ℚ)

private def form_00000011000 : CornerBilinear := cornerBilinearOf 1 shift_00000011000 mixed_00000011000

private theorem check_00000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011000) (cross:=mixed_00000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011000) (ps:=profiles) box_00000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw16,pw53] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00000011001 : RayRectangle := box_0000001100.half true true

private def box_000000110010 : RayRectangle := box_00000011001.half false false

private def box_0000001100100 : RayRectangle := box_000000110010.half true false

private def pw125 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2749017/4194304:ℚ) (5119023828403,5119023828429) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4190809/4194304:ℚ) (9986796155620,9986796155623) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (3935655/4194304:ℚ) (9040387919076,9040387919086) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3011161/4194304:ℚ) (5914020174110,5914020174134) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw125,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (11315453/16777216:ℚ) (5356676410885,5356676410910) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16558333/16777216:ℚ) (9794009238353,9794009238357) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15685379/16777216:ℚ) (8988343529795,8988343529805) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (12626173/16777216:ℚ) (6372932155016,6372932155038) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw130,pw110,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (10867715/16777216:ℚ) (5024642277738,5024642277764) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (16634883/16777216:ℚ) (9865870451746,9865870451750) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (15608829/16777216:ℚ) (8918916585015,8918916585025) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (12178435/16777216:ℚ) (6018478063568,6018478063592) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw130,pw125,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw139.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001100100 : Fin 3 → ℚ := ![(2315/65536:ℚ), (2393747/8388608:ℚ), (-180225/262144:ℚ)]

private def mixed_0000001100100 : ℚ := (91/4096:ℚ)

private def form_0000001100100 : CornerBilinear := cornerBilinearOf 1 shift_0000001100100 mixed_0000001100100

private theorem check_0000001100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001100100) (cross:=mixed_0000001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001100100) (ps:=profiles) box_0000001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw19,pw16,pw80] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0000001100101 : RayRectangle := box_000000110010.half true true

private theorem check_0000001100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100101 :=
  adaptiveCornerCheck_omitted (r:=box_0000001100101) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5823155146076,5823155146100),
    (8347703019937,8347703019968),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110010 :=
  adaptiveCornerCheck_split box_000000110010 true check_0000001100100 check_0000001100101

private def box_000000110011 : RayRectangle := box_00000011001.half false true

private def pw141 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw142 := cornerPower qLo qHi (10421077/16777216:ℚ) (4701302526907,4701302526934) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16712533/16777216:ℚ) (9938962183908,9938962183912) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15531179/16777216:ℚ) (8848695194181,8848695194191) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (11731797/16777216:ℚ) (5672409633593,5672409633618) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw130,pw141,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (20585679/33554432:ℚ) (4609939383497,4609939383524) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33168591/33554432:ℚ) (9818359771473,9818359771477) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30794545/33554432:ℚ) (8728081227962,8728081227973) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (23731407/33554432:ℚ) (5775369707878,5775369707902) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw115,pw141,![pw146,pw147,pw148,pw149]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw54.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw150.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000110011 : Fin 3 → ℚ := ![(9649/262144:ℚ), (4834645/16777216:ℚ), (-358347/524288:ℚ)]

private def mixed_000000110011 : ℚ := (199/8192:ℚ)

private def form_000000110011 : CornerBilinear := cornerBilinearOf 1 shift_000000110011 mixed_000000110011

private theorem check_000000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110011) (cross:=mixed_000000110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110011) (ps:=profiles) box_000000110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt24 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw19,pw18,pw80] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011001 :=
  adaptiveCornerCheck_split box_00000011001 false check_000000110010 check_000000110011

private theorem check_0000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100 :=
  adaptiveCornerCheck_split box_0000001100 true check_00000011000 check_00000011001

private def box_0000001101 : RayRectangle := box_000000110.half false true

private def pw151 := cornerPower qLo qHi (20072797/33554432:ℚ) (4429230676278,4429230676305) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32655709/33554432:ℚ) (9578821160396,9578821160401) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (30258851/33554432:ℚ) (8488661417124,8488661417137) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (24267101/33554432:ℚ) (5983359079954,5983359079978) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw21,pw141,![pw151,pw152,pw153,pw154]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw150.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001101 : Fin 3 → ℚ := ![(9283/262144:ℚ), (2385491/8388608:ℚ), (-1446515/2097152:ℚ)]

private def mixed_0000001101 : ℚ := (179/8192:ℚ)

private def form_0000001101 : CornerBilinear := cornerBilinearOf 1 shift_0000001101 mixed_0000001101

private theorem check_0000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001101) (cross:=mixed_0000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001101) (ps:=profiles) box_0000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt29 pt19 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw18,pw53] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_split box_000000110 false check_0000001100 check_0000001101

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private theorem check_00000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011100 :=
  adaptiveCornerCheck_omitted (r:=box_00000011100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000011101 : RayRectangle := box_0000001110.half true true

private theorem check_00000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011101 :=
  adaptiveCornerCheck_omitted (r:=box_00000011101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110 :=
  adaptiveCornerCheck_split box_0000001110 true check_00000011100 check_00000011101

private def box_0000001111 : RayRectangle := box_000000111.half false true

private def box_00000011110 : RayRectangle := box_0000001111.half true false

private def pw155 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw156 := cornerPower qLo qHi (9403361/16777216:ℚ) (3994681163969,3994681163997) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (16743393/16777216:ℚ) (9968065876920,9968065876923) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (15238175/16777216:ℚ) (8585572669734,8585572669745) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (10976225/16777216:ℚ) (5104390378655,5104390378681) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw115,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (9147461/16777216:ℚ) (3823756611997,3823756612024) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (16487493/16777216:ℚ) (9727681170349,9727681170354) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (14969787/16777216:ℚ) (8347137749241,8347137749254) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (11244613/16777216:ℚ) (5303621649270,5303621649296) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw21,pw155,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw164.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011110 : Fin 3 → ℚ := ![(11113/262144:ℚ), (5013527/16777216:ℚ), (-699003/1048576:ℚ)]

private def mixed_00000011110 : ℚ := (541/16384:ℚ)

private def form_00000011110 : CornerBilinear := cornerBilinearOf 1 shift_00000011110 mixed_00000011110

private theorem check_00000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011110) (cross:=mixed_00000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011110) (ps:=profiles) box_00000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw19,pw18,pw90] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00000011111 : RayRectangle := box_0000001111.half true true

private def box_000000111110 : RayRectangle := box_00000011111.half false false

private theorem check_000000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111110 :=
  adaptiveCornerCheck_omitted (r:=box_000000111110) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4842040359606,4842040359633),
    (7924470231221,7924470231258),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000111111 : RayRectangle := box_00000011111.half false true

private def box_0000001111110 : RayRectangle := box_000000111111.half true false

private theorem check_0000001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111110 :=
  adaptiveCornerCheck_omitted (r:=box_0000001111110) (main:=1) ![⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3842044763828,3842044763856),
    (7142184228789,7142184228836),
    (6907329645557,6907329645606)⟩,⟨(5226462785597,5226462785623),
    (8031758343689,8031758343724),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001111111 : RayRectangle := box_000000111111.half true true

private theorem check_0000001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111111 :=
  adaptiveCornerCheck_omitted (r:=box_0000001111111) (main:=1) ![⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(4842040359606,4842040359633),
    (7816141442623,7816141442661),
    (7484547983565,7484547983607)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111111 :=
  adaptiveCornerCheck_split box_000000111111 true check_0000001111110 check_0000001111111

private theorem check_00000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011111 :=
  adaptiveCornerCheck_split box_00000011111 false check_000000111110 check_000000111111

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

private def pw165 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw81,pw0,![pw165,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (21599679/33554432:ℚ) (4974993999618,4974993999645) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (29988287/33554432:ℚ) (8368673618613,8368673618626) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (28731969/33554432:ℚ) (7819844022410,7819844022426) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw81,pw81,![pw168,pw169,pw170,pw169]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw90.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(52451/2097152:ℚ), (4348195/16777216:ℚ), (-1517417/2097152:ℚ)]

private def mixed_0000010 : ℚ := (1015/131072:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw16,pw171] (by decide +kernel) (gx:=gap23Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw172 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw173 := cornerPower qLo qHi (16527859/33554432:ℚ) (3255151932387,3255151932414) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (33305075/33554432:ℚ) (9882471092053,9882471092056) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (29609485/33554432:ℚ) (8201746876796,8201746876810) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (20722163/33554432:ℚ) (4658476205348,4658476205375) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw21,pw172,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (14488597/33554432:ℚ) (2641963637980,2641963638006) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (31265813/33554432:ℚ) (8940732227943,8940732227953) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (27454443/33554432:ℚ) (7275966975567,7275966975586) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (22877205/33554432:ℚ) (5449370764125,5449370764150) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw81,pw172,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw181.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(11641/262144:ℚ), (5019505/16777216:ℚ), (-351383/524288:ℚ)]

private def mixed_0000011 : ℚ := (17619/524288:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw18,pw54] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw182 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw182,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (10425773/33554432:ℚ) (1568220250933,1568220250955) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (27202989/33554432:ℚ) (7170627978201,7170627978220) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (23128659/33554432:ℚ) (5544609309800,5544609309825) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw172,pw172,![pw185,pw186,pw187,pw186]⟩

private def pw188 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw181.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(191977/1048576:ℚ), (6622045/16777216:ℚ), (-31771/65536:ℚ)]

private def mixed_00001 : ℚ := (159107/524288:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw18,pw54,pw189] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_omitted (r:=box_000100000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001 : RayRectangle := box_00010000.half false true

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_omitted (r:=box_000100001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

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

private def box_00010010000 : RayRectangle := box_0001001000.half true false

private def box_000100100000 : RayRectangle := box_00010010000.half false false

private theorem check_000100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100000 :=
  adaptiveCornerCheck_omitted (r:=box_000100100000) (main:=1) ![⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(4468567003625,4468567003653),
    (7706736735661,7706736735700),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100100001 : RayRectangle := box_00010010000.half false true

private def pw190 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (4068185/8388608:ℚ) (3175874951337,3175874951364) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (8262489/8388608:ℚ) (9762757958180,9762757958185) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (7335079/8388608:ℚ) (8083888129012,8083888129027) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (5247833/8388608:ℚ) (4754747479045,4754747479072) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw190,pw172,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw196 := cornerPower qLo qHi (7259425/16777216:ℚ) (2650712529182,2650712529209) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (16696609/16777216:ℚ) (9923956739639,9923956739643) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (14498527/16777216:ℚ) (7934502378897,7934502378913) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (9618721/16777216:ℚ) (4140654455583,4140654455610) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw190,pw195,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (8008839/16777216:ℚ) (3097339175368,3097339175395) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16397447/16777216:ℚ) (9643610732862,9643610732867) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (14535545/16777216:ℚ) (7966635420662,7966635420677) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (10630279/16777216:ℚ) (4851764219268,4851764219294) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw43,pw172,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (14264751/33554432:ℚ) (2577561888046,2577561888073) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33139119/33554432:ℚ) (9804535965686,9804535965690) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (28726865/33554432:ℚ) (7817642415433,7817642415449) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (19507631/33554432:ℚ) (4233206339644,4233206339672) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw43,pw195,![pw204,pw205,pw206,pw207]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw53.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw208.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100001 : Fin 3 → ℚ := ![(7393/131072:ℚ), (2707073/8388608:ℚ), (-652349/1048576:ℚ)]

private def mixed_000100100001 : ℚ := (963/16384:ℚ)

private def form_000100100001 : CornerBilinear := cornerBilinearOf 1 shift_000100100001 mixed_000100100001

private theorem check_000100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100001) (cross:=mixed_000100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100001) (ps:=profiles) box_000100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw29,pw140] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010000 :=
  adaptiveCornerCheck_split box_00010010000 false check_000100100000 check_000100100001

private def box_00010010001 : RayRectangle := box_0001001000.half true true

private theorem check_00010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010010001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001000 :=
  adaptiveCornerCheck_split box_0001001000 true check_00010010000 check_00010010001

private def box_0001001001 : RayRectangle := box_000100100.half false true

private def box_00010010010 : RayRectangle := box_0001001001.half true false

private def pw209 := cornerPower qLo qHi (15507729/33554432:ℚ) (2942509634129,2942509634156) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32284945/33554432:ℚ) (9407021369162,9407021369169) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (28532463/33554432:ℚ) (7733957721657,7733957721674) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (21799185/33554432:ℚ) (5048022165951,5048022165977) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw55,pw172,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (6878405/16777216:ℚ) (2433613238780,2433613238806) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (16315589/16777216:ℚ) (9567418879087,9567418879093) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (14093115/16777216:ℚ) (7585738938043,7585738938060) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (10024133/16777216:ℚ) (4420654388180,4420654388207) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw55,pw195,![pw213,pw214,pw215,pw216]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw64.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010010010 : Fin 3 → ℚ := ![(30403/524288:ℚ), (5436583/16777216:ℚ), (-650135/1048576:ℚ)]

private def mixed_00010010010 : ℚ := (251/4096:ℚ)

private def form_00010010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010010 mixed_00010010010

private theorem check_00010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010010) (cross:=mixed_00010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010010) (ps:=profiles) box_00010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw29,pw140] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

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

private def pw217 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw218 := cornerPower qLo qHi (6010531/16777216:ℚ) (1965226157480,1965226157504) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16496291/16777216:ℚ) (9735909760361,9735909760366) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (13912413/16777216:ℚ) (7432157693286,7432157693304) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (9156259/16777216:ℚ) (3829587232298,3829587232326) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw55,pw217,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (11012027/33554432:ℚ) (1710268063841,1710268063864) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31983547/33554432:ℚ) (9268210829072,9268210829079) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (26736709/33554432:ℚ) (6976799147080,6976799147100) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (19400635/33554432:ℚ) (4196465113117,4196465113145) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw81,pw217,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw226.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100101 : Fin 3 → ℚ := ![(8729/131072:ℚ), (5614605/16777216:ℚ), (-629127/1048576:ℚ)]

private def mixed_000100101 : ℚ := (10097/131072:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt36 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw19,pw29,pw124] (by decide +kernel) (gx:=gap11Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def box_0001001110 : RayRectangle := box_000100111.half true false

private def pw228 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw229 := cornerPower qLo qHi (5151581/16777216:ℚ) (1539089722909,1539089722932) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16685917/16777216:ℚ) (9913886190092,9913886190095) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (13722787/16777216:ℚ) (7272241937711,7272241937730) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8297309/16777216:ℚ) (3276015854787,3276015854814) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw55,pw228,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (9301701/33554432:ℚ) (1308816256287,1308816256308) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (32370373/33554432:ℚ) (9446504098641,9446504098647) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (26349883/33554432:ℚ) (6817491163079,6817491163100) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (17690309/33554432:ℚ) (3625412986427,3625412986455) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw81,pw228,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw237.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001001110 : Fin 3 → ℚ := ![(84985/1048576:ℚ), (5964195/16777216:ℚ), (-285431/524288:ℚ)]

private def mixed_0001001110 : ℚ := (3787/32768:ℚ)

private def form_0001001110 : CornerBilinear := cornerBilinearOf 1 shift_0001001110 mixed_0001001110

private theorem check_0001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001110) (cross:=mixed_0001001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001110) (ps:=profiles) box_0001001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw19,pw53,pw238] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_0001001111 : RayRectangle := box_000100111.half true true

private theorem check_0001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001111 :=
  adaptiveCornerCheck_omitted (r:=box_0001001111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_split box_000100111 true check_0001001110 check_0001001111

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

private def pw239 := cornerPower qLo qHi (7615473/33554432:ℚ) (953235334596,953235334614) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (32781297/33554432:ℚ) (9637274328878,9637274328883) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (25938959/33554432:ℚ) (6649751166296,6649751166318) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16004081/33554432:ℚ) (3093172943437,3093172943464) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw81,pw188,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (465523/4194304:ℚ) (306765534184,306765534194) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3611251/4194304:ℚ) (7888127174270,7888127174285) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2680205/4194304:ℚ) (4917423871645,4917423871672) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2562675/4194304:ℚ) (4580061643939,4580061643966) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw172,pw188,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110 : Fin 3 → ℚ := ![(237275/2097152:ℚ), (6360303/16777216:ℚ), (-2164215/4194304:ℚ)]

private def mixed_000110 : ℚ := (171535/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt49 pt38 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw19,pw53,pw64] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def pw248 := cornerPower qLo qHi (3314903/16777216:ℚ) (765229371288,765229371304) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (15897815/16777216:ℚ) (9182050613781,9182050613790) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (12413737/16777216:ℚ) (6203822971373,6203822971396) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8557783/16777216:ℚ) (3440507753604,3440507753632) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw110,pw188,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (3402971/33554432:ℚ) (265900415043,265900415053) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (32763099/33554432:ℚ) (9628796196072,9628796196077) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (23860005/33554432:ℚ) (5825051445164,5825051445188) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (13888731/33554432:ℚ) (2470705347405,2470705347432) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw110,pw98,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (176599/1048576:ℚ) (594093099214,594093099228) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (963031/1048576:ℚ) (8738167132591,8738167132602) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (740905/1048576:ℚ) (5766713784159,5766713784183) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (569815/1048576:ℚ) (3803621255593,3803621255621) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw141,pw188,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (1240799/16777216:ℚ) (161204867682,161204867690) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (15920863/16777216:ℚ) (9203158199279,9203158199287) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (11342113/16777216:ℚ) (5376693534824,5376693534849) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7532255/16777216:ℚ) (2810335405359,2810335405386) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw141,pw98,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw264.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw264 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111001 : Fin 3 → ℚ := ![(46117/262144:ℚ), (1862041/4194304:ℚ), (-62471/262144:ℚ)]

private def mixed_000111001 : ℚ := (57265/131072:ℚ)

private def form_000111001 : CornerBilinear := cornerBilinearOf 1 shift_000111001 mixed_000111001

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111001) (cross:=mixed_000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111001) (ps:=profiles) box_000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw265,pw19,pw90,pw164] (by decide +kernel) (gx:=gap19Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw266 := cornerPower qLo qHi (23671/1048576:ℚ) (24577867308,24577867312) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (941175/1048576:ℚ) (8425941777048,8425941777060) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (631689/1048576:ℚ) (4478732704925,4478732704953) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (547959/1048576:ℚ) (3574994589136,3574994589164) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw172,pw98,![pw266,pw267,pw268,pw269]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw181.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw270 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(143971/524288:ℚ), (1060363/2097152:ℚ), (-3633/131072:ℚ)]

private def mixed_00011101 : ℚ := (101429/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw270,pw16,pw109,pw150] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw271 := cornerPower qLo qHi (1041341/33554432:ℚ) (40703132223,40703132228) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (32498621/33554432:ℚ) (9505891687250,9505891687256) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (22027331/33554432:ℚ) (5132014239281,5132014239307) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (13624253/33554432:ℚ) (2396551298801,2396551298827) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw141,pw37,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (192951/33554432:ℚ) (2813221836,2813221839) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (31264329/33554432:ℚ) (8940059638223,8940059638233) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (19067319/33554432:ℚ) (4082767921570,4082767921598) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16584265/33554432:ℚ) (3272777050689,3272777050717) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw172,pw37,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw279.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw279 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw280 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(676347/1048576:ℚ), (6328005/8388608:ℚ), (2057489/1048576:ℚ)]

private def mixed_000111110 : ℚ := (244917/65536:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw16,pw124,pw281] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw282 := cornerPower qLo qHi (429871/16777216:ℚ) (30041361037,30041361041) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (19304239/16777216:ℚ) (12490395407090,12490395407112) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (14250193/16777216:ℚ) (7720181427165,7720181427182) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw98,![pw282,pw283,pw284,pw282]⟩

private def pw285 := cornerPower qLo qHi (76965/2097152:ℚ) (53093976985,53093976990) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (2544475/2097152:ℚ) (13585842447907,13585842447938) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1649829/2097152:ℚ) (6836931213899,6836931213919) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw188,![pw285,pw286,pw287,pw285]⟩

private def pw288 := cornerPower qLo qHi (890453/16777216:ℚ) (95279664196,95279664202) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (17983915/16777216:ℚ) (11163730817734,11163730817746) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (11376213/16777216:ℚ) (5402336972875,5402336972901) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (3303851/16777216:ℚ) (761189600052,761189600068) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw81,pw98,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (4888811/33554432:ℚ) (472177120769,472177120782) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (37054229/33554432:ℚ) (11702878312498,11702878312513) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (21666027/33554432:ℚ) (4999236752204,4999236752230) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3499797/33554432:ℚ) (277991271252,277991271262) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw81,pw188,![pw292,pw293,pw294,pw295]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw264.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw264 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw296 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw297 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_0010001 : Fin 3 → ℚ := ![(2570379/4194304:ℚ), (1654055/2097152:ℚ), (-2030461/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-1016723/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw296,pw297,pw29,pw265] (by decide +kernel) (gx:=gap12Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw298 := cornerPower qLo qHi (3735533/16777216:ℚ) (924745578199,924745578217) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (21430291/16777216:ℚ) (14739897611125,14739897611167) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (12124141/16777216:ℚ) (5976006425172,5976006425195) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw172,![pw298,pw299,pw300,pw298]⟩

private def pw301 := cornerPower qLo qHi (5838027/16777216:ℚ) (1876583631470,1876583631495) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (19327797/16777216:ℚ) (12514563137588,12514563137610) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (10032331/16777216:ℚ) (4426385917342,4426385917369) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1643723/16777216:ℚ) (251735914454,251735914463) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw81,pw172,![pw301,pw302,pw303,pw304]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw247.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw305 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(542275/2097152:ℚ), (4673193/8388608:ℚ), (-2117895/2097152:ℚ)]

private def mixed_001001 : ℚ := (-547617/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw305,pw64,pw247] (by decide +kernel) (gx:=gap12Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_omitted (r:=box_0010100) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010101 : RayRectangle := box_001010.half true true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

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

private def pw306 := cornerPower qLo qHi (10738497/16777216:ℚ) (4930281075731,4930281075757) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (22815935/16777216:ℚ) (16278771138167,16278771138224) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw306,pw307,pw306,pw306]⟩

private def pw308 := cornerPower qLo qHi (26086623/33554432:ℚ) (6709850327844,6709850327865) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (41022241/33554432:ℚ) (13750511995909,13750511995941) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (17698015/33554432:ℚ) (3627916358416,3627916358444) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw81,pw0,![pw308,pw309,pw310,pw310]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw181.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw311 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(393957/4194304:ℚ), (4055345/8388608:ℚ), (-1808971/2097152:ℚ)]

private def mixed_00110 : ℚ := (-404641/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw311,pw90,pw140] (by decide +kernel) (gx:=gap12Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw312 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw188,pw0,![pw312,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (5983461/33554432:ℚ) (650405428937,650405428952) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (22760677/33554432:ℚ) (5405442430427,5405442430453) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (19182363/33554432:ℚ) (4121880199986,4121880200014) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (31149285/33554432:ℚ) (8887975393681,8887975393691) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw188,pw172,![pw315,pw316,pw317,pw318]⟩

private def shift_01000 : Fin 3 → ℚ := ![(-289251/2097152:ℚ), (3929225/16777216:ℚ), (-1500133/2097152:ℚ)]

private def mixed_01000 : ℚ := (-165247/1048576:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw64,pw80,pw311] (by decide +kernel) (gx:=gap31Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw319 := cornerPower qLo qHi (7575/8388608:ℚ) (149584689,149584692) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (6299031/8388608:ℚ) (6350458181645,6350458181668) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (4186729/8388608:ℚ) (3323796790904,3323796790932) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw188,pw188,![pw319,pw320,pw321,pw320]⟩

private def shift_010010 : Fin 3 → ℚ := ![(78053/262144:ℚ), (7908899/16777216:ℚ), (-1010429/4194304:ℚ)]

private def mixed_010010 : ℚ := (187107/262144:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt50 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw29,pw109,pw18] (by decide +kernel) (gx:=gap31Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw322 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw323 := cornerPower qLo qHi (740493/16777216:ℚ) (71131259948,71131259954) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (16036723/16777216:ℚ) (9309534593832,9309534593840) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (9129101/16777216:ℚ) (3811599616736,3811599616764) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (7648115/16777216:ℚ) (2879157994289,2879157994316) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw172,pw322,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (2745925/16777216:ℚ) (567766787627,567766787641) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (14031291/16777216:ℚ) (7533063389816,7533063389833) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (6940229/16777216:ℚ) (2468373153109,2468373153135) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (9836987/16777216:ℚ) (4290561030373,4290561030400) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw188,pw322,![pw327,pw328,pw329,pw330]⟩

private def gap38Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010011 : Fin 3 → ℚ := ![(11465/262144:ℚ), (3637251/8388608:ℚ), (-822413/2097152:ℚ)]

private def mixed_010011 : ℚ := (-79245/262144:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt69 pt68 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw270,pw16,pw140,pw80] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw331 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw322,pw0,![pw331,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (5156823/16777216:ℚ) (1541572676652,1541572676674) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (11620393/16777216:ℚ) (5587273611950,5587273611975) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw322,pw322,![pw334,pw335,pw334,pw335]⟩

private def gap39Cap : ℚ := 4*(pw172.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw172 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw336 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-156873/1048576:ℚ), (3231785/8388608:ℚ), (-9478717/16777216:ℚ)]

private def mixed_0101 : ℚ := (-90247/524288:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw53,pw140,pw336] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def box_011000000 : RayRectangle := box_01100000.half true false

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_omitted (r:=box_011000000) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000001 : RayRectangle := box_01100000.half true true

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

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

private def pw337 := cornerPower qLo qHi (3401807/33554432:ℚ) (265756273461,265756273470) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (30152625/33554432:ℚ) (8441477908949,8441477908961) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15984719/33554432:ℚ) (3087243841163,3087243841190) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17569713/33554432:ℚ) (3586319324493,3586319324521) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw217,pw322,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (1273243/4194304:ℚ) (1511429423300,1511429423322) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3969637/4194304:ℚ) (9164419435512,9164419435520) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1797531/4194304:ℚ) (2610717779046,2610717779073) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1348197/4194304:ℚ) (1654861318789,1654861318812) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw217,pw188,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (12492149/33554432:ℚ) (2088682388840,2088682388865) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (29450891/33554432:ℚ) (8132228463035,8132228463049) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (12673675/33554432:ℚ) (2136991749353,2136991749378) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw188,pw188,![pw345,pw346,pw345,pw347]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw247.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(7109/2097152:ℚ), (27755/65536:ℚ), (-3238319/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-108081/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt70 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw16,pw181,pw238] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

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

private def pw348 := cornerPower qLo qHi (1924075/8388608:ℚ) (969320399149,969320399167) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (6464533/8388608:ℚ) (6616939208685,6616939208706) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (2972651/8388608:ℚ) (1931530291743,1931530291767) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (5415957/8388608:ℚ) (4998432567603,4998432567629) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw98,pw322,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (7410935/16777216:ℚ) (2738930315939,2738930315966) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (13560585/16777216:ℚ) (7136474782476,7136474782496) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (5313783/16777216:ℚ) (1616600600616,1616600600639) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (7269129/16777216:ℚ) (2656330764433,2656330764459) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw98,pw188,![pw352,pw353,pw354,pw355]⟩

private def shift_0111000 : Fin 3 → ℚ := ![(-53649/1048576:ℚ), (3438233/8388608:ℚ), (-3056537/4194304:ℚ)]

private def mixed_0111000 : ℚ := (-125271/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw54,pw208,pw140] (by decide +kernel) (gx:=gap32Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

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

private def pw356 := cornerPower qLo qHi (345921/524288:ℚ) (5173290699889,5173290699915) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (440511/524288:ℚ) (7588500671499,7588500671517) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (149313/524288:ℚ) (1365987940785,1365987940806) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (112831/524288:ℚ) (876205088353,876205088370) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw98,pw172,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (12322183/16777216:ℚ) (6131460335678,6131460335701) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (12843641/16777216:ℚ) (6547779505334,6547779505355) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3933575/16777216:ℚ) (1003646262386,1003646262404) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (4455033/16777216:ℚ) (1222557449468,1222557449489) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw322,pw172,![pw360,pw361,pw362,pw363]⟩

private def gap42Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw188.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw188 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-260097/1048576:ℚ), (3231785/8388608:ℚ), (-185691/262144:ℚ)]

private def mixed_011101 : ℚ := (27981/262144:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt72 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw53,pw226,pw109] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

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

private def pw364 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw364,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (10094231/16777216:ℚ) (4469750925182,4469750925209) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (6682985/16777216:ℚ) (2324942283944,2324942283970) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1705623/16777216:ℚ) (266925964076,266925964085) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (15071593/16777216:ℚ) (8437289987064,8437289987076) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw172,pw322,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-11611/65536:ℚ), (3231785/8388608:ℚ), (-9478717/16777216:ℚ)]

private def mixed_100 : ℚ := (-1727201/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw109,pw281,pw371] (by decide +kernel) (gx:=gap43Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw372 := cornerPower qLo qHi (4978941/4194304:ℚ) (13123309507349,13123309507376) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (3409667/4194304:ℚ) (7201714339887,7201714339906) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (784637/4194304:ℚ) (701715989286,701715989301) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw322,pw0,![pw372,pw373,pw374,pw374]⟩

private def pw375 := cornerPower qLo qHi (12854257/8388608:ℚ) (19669078721522,19669078721615) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (3922959/8388608:ℚ) (2998069594070,2998069594097) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (271345/8388608:ℚ) (43464979418,43464979423) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw375,pw376,pw377,pw377]⟩

private def gap44Cap : ℚ := 4*(pw172.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw172 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw378 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-11611/65536:ℚ), (3231785/8388608:ℚ), (-6370333/8388608:ℚ)]

private def mixed_101 : ℚ := (-427671/2097152:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt82 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw378,pw53,pw237,pw54] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw379 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw380 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw379,pw379,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (64319673/33554432:ℚ) (28047928510561,28047928510759) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (2789191/33554432:ℚ) (194003678955,194003678963) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw381,pw382,pw382,pw382]⟩

private def gap45Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw383 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw384 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw385 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-1973053/8388608:ℚ), (5327699/16777216:ℚ), (-5143825/8388608:ℚ)]

private def mixed_11 : ℚ := (-317623/1048576:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw383,pw227,pw384,pw385] (by decide +kernel) (gx:=gap37Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)], ![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)], ![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(3965348441/8388608000:ℚ), (801014413/2097152000:ℚ), (1219201907/8388608000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(247836271/524288000:ℚ), (3310462831/8388608000:ℚ), (1112764833/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(497319787/1048576000:ℚ), (3190854087/8388608000:ℚ), (1219195617/8388608000:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)], ![(813399703/1677721600:ℚ), (3182887477/8388608000:ℚ), (142340251/1048576000:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(20332571/41943040:ℚ), (3209495437/8388608000:ℚ), (1112598363/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox11001101Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw4 := cornerPower qLo qHi (29270803/33554432:ℚ) (8053553451268,8053553451283) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33465107/33554432:ℚ) (9957839697197,9957839697200) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33643757/33554432:ℚ) (10042226007046,10042226007049) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (14120341/16777216:ℚ) (7608979091150,7608979091167) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16217493/16777216:ℚ) (9476407164121,9476407164127) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16288363/16777216:ℚ) (9542126900917,9542126900923) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (15168917/16777216:ℚ) (8523806996791,8523806996803) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_000000000 : Fin 3 → ℚ := ![(20905/1048576:ℚ), (3675491/16777216:ℚ), (-50047/65536:ℚ)]

private def mixed_000000000 : ℚ := (175/65536:ℚ)

private def form_000000000 : CornerBilinear := cornerBilinearOf 1 shift_000000000 mixed_000000000

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000) (cross:=mixed_000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000) (ps:=profiles) box_000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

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

private def pw21 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (29013271/33554432:ℚ) (7941536767454,7941536767469) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33207575/33554432:ℚ) (9836656209646,9836656209651) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33377001/33554432:ℚ) (9916319183732,9916319183735) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (29537559/33554432:ℚ) (8170191625984,8170191625998) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw27 := cornerPower qLo qHi (27169603/33554432:ℚ) (7156684600325,7156684600344) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (33461059/33554432:ℚ) (9955930648342,9955930648345) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (33123517/33554432:ℚ) (9797220776882,9797220776887) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (27693891/33554432:ℚ) (7376802461978,7376802461996) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (7188935/8388608:ℚ) (7830100641120,7830100641136) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8237511/8388608:ℚ) (9716021698593,9716021698598) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (8277561/8388608:ℚ) (9790999154733,9790999154738) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (7451079/8388608:ℚ) (8287448058886,8287448058899) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (420503/524288:ℚ) (7049515896915,7049515896935) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (518807/524288:ℚ) (9834812573553,9834812573557) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (513385/524288:ℚ) (9672404619480,9672404619486) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (436887/524288:ℚ) (7489791171767,7489791171785) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw41.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000000001001 : Fin 3 → ℚ := ![(6293/262144:ℚ), (1930261/8388608:ℚ), (-196883/262144:ℚ)]

private def mixed_000000001001 : ℚ := (15/2048:ℚ)

private def form_000000001001 : CornerBilinear := cornerBilinearOf 1 shift_000000001001 mixed_000000001001

private theorem check_000000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001001) (cross:=mixed_000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001001) (ps:=profiles) box_000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw19,pw43] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000100 :=
  adaptiveCornerCheck_split box_00000000100 false check_000000001000 check_000000001001

private def box_00000000101 : RayRectangle := box_0000000010.half true true

private def box_000000001010 : RayRectangle := box_00000000101.half false false

private theorem check_000000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001010 :=
  adaptiveCornerCheck_omitted (r:=box_000000001010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(6869504839134,6869504839154),
    (8955486226506,8955486226527),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000001011 : RayRectangle := box_00000000101.half false true

private def box_0000000010110 : RayRectangle := box_000000001011.half true false

private theorem check_0000000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010110 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010110) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(7305676926959,7305676926977),
    (9053944576526,9053944576545),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000010111 : RayRectangle := box_000000001011.half true true

private theorem check_0000000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010111 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010111) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(6869504839134,6869504839154),
    (8856253776909,8856253776931),
    (8553695213410,8553695213437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001011 :=
  adaptiveCornerCheck_split box_000000001011 true check_0000000010110 check_0000000010111

private theorem check_00000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000101 :=
  adaptiveCornerCheck_split box_00000000101 false check_000000001010 check_000000001011

private theorem check_0000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010 :=
  adaptiveCornerCheck_split box_0000000010 true check_00000000100 check_00000000101

private def box_0000000011 : RayRectangle := box_000000001.half false true

private def pw44 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw45 := cornerPower qLo qHi (25074953/33554432:ℚ) (6302121447794,6302121447817) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33463561/33554432:ℚ) (9957110583048,9957110583052) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (32596727/33554432:ℚ) (9551414135780,9551414135786) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (26123529/33554432:ℚ) (6724902201805,6724902201826) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (12280257/16777216:ℚ) (6098427483196,6098427483219) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (16474561/16777216:ℚ) (9715590796270,9715590796275) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (16031295/16777216:ℚ) (9304540827985,9304540827993) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (13328833/16777216:ℚ) (6944136239854,6944136239874) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000011 : Fin 3 → ℚ := ![(13563/524288:ℚ), (983743/4194304:ℚ), (-782223/1048576:ℚ)]

private def mixed_0000000011 : ℚ := (619/65536:ℚ)

private def form_0000000011 : CornerBilinear := cornerBilinearOf 1 shift_0000000011 mixed_0000000011

private theorem check_0000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000011) (cross:=mixed_0000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000011) (ps:=profiles) box_0000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw19,pw43] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_split box_000000001 false check_0000000010 check_0000000011

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw55 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw55,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (11765863/16777216:ℚ) (5698537967428,5698537967452) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (15960167/16777216:ℚ) (9239194432404,9239194432412) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15497113/16777216:ℚ) (8817952908190,8817952908200) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (13863015/16777216:ℚ) (7390375682004,7390375682022) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw58,pw59,pw60,pw61]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12417/524288:ℚ), (1914689/8388608:ℚ), (-791135/1048576:ℚ)]

private def mixed_00000001 : ℚ := (841/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw19,pw19,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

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

private def box_000000100100 : RayRectangle := box_00000010010.half false false

private def box_0000001001000 : RayRectangle := box_000000100100.half true false

private theorem check_0000001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001001000) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(6655154858678,6655154858699),
    (8756226075852,8756226075877),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001001001 : RayRectangle := box_000000100100.half true true

private theorem check_0000001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001001001) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(6234031151745,6234031151768),
    (8553695213410,8553695213437),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100100 :=
  adaptiveCornerCheck_split box_000000100100 true check_0000001001000 check_0000001001001

private def box_000000100101 : RayRectangle := box_00000010010.half false true

private def pw64 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (12408865/16777216:ℚ) (6199964340192,6199964340215) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16603169/16777216:ℚ) (9836075452864,9836075452868) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (16164831/16777216:ℚ) (9427680859226,9427680859233) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (13195297/16777216:ℚ) (6834193330037,6834193330057) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw44,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw70 := cornerPower qLo qHi (11493823/16777216:ℚ) (5491125436977,5491125437002) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (16736703/16777216:ℚ) (9961753952665,9961753952668) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16031297/16777216:ℚ) (9304542667805,9304542667813) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (12280255/16777216:ℚ) (6098425908998,6098425909021) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw64,pw69,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (2841337/4194304:ℚ) (5394161529228,5394161529253) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (4152057/4194304:ℚ) (9840826105044,9840826105048) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3974407/4194304:ℚ) (9181879430500,9181879430508) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3103481/4194304:ℚ) (6203971093305,6203971093328) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw69,![pw74,pw75,pw76,pw77]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw78.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100101 : Fin 3 → ℚ := ![(1015/32768:ℚ), (2069237/8388608:ℚ), (-382641/524288:ℚ)]

private def mixed_000000100101 : ℚ := (133/8192:ℚ)

private def form_000000100101 : CornerBilinear := cornerBilinearOf 1 shift_000000100101 mixed_000000100101

private theorem check_000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100101) (cross:=mixed_000000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100101) (ps:=profiles) box_000000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt9 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw41,pw42] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_split box_00000010010 false check_000000100100 check_000000100101

private def box_00000010011 : RayRectangle := box_0000001001.half true true

private def box_000000100110 : RayRectangle := box_00000010011.half false false

private theorem check_000000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110 :=
  adaptiveCornerCheck_omitted (r:=box_000000100110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(5621617296675,5621617296700),
    (8347703019937,8347703019968),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100111 : RayRectangle := box_00000010011.half false true

private def box_0000001001110 : RayRectangle := box_000000100111.half true false

private theorem check_0000001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001110 :=
  adaptiveCornerCheck_omitted (r:=box_0000001001110) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(6027300907003,6027300907026),
    (8451144436577,8451144436606),
    (8138039096533,8138039096566)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001001111 : RayRectangle := box_000000100111.half true true

private theorem check_0000001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001111 :=
  adaptiveCornerCheck_omitted (r:=box_0000001001111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5621617296675,5621617296700),
    (8243344026051,8243344026083),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100111 :=
  adaptiveCornerCheck_split box_000000100111 true check_0000001001110 check_0000001001111

private theorem check_00000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011 :=
  adaptiveCornerCheck_split box_00000010011 false check_000000100110 check_000000100111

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

private def pw79 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (24046105/33554432:ℚ) (5897225838834,5897225838858) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (32434713/33554432:ℚ) (9476280745640,9476280745646) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (31528423/33554432:ℚ) (9060048032000,9060048032010) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (27191833/33554432:ℚ) (7165967655780,7165967655800) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw79,pw44,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (11108417/16777216:ℚ) (5202168035929,5202168035955) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16351297/16777216:ℚ) (9600627770398,9600627770404) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (15630271/16777216:ℚ) (8938343350034,8938343350044) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (12681281/16777216:ℚ) (6417074450744,6417074450766) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw79,pw69,![pw84,pw85,pw86,pw87]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011000 : Fin 3 → ℚ := ![(16443/524288:ℚ), (1036141/4194304:ℚ), (-23901/32768:ℚ)]

private def mixed_00000011000 : ℚ := (547/32768:ℚ)

private def form_00000011000 : CornerBilinear := cornerBilinearOf 1 shift_00000011000 mixed_00000011000

private theorem check_00000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011000) (cross:=mixed_00000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011000) (ps:=profiles) box_00000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw41,pw42] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00000011001 : RayRectangle := box_0000001100.half true true

private def pw88 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw89 := cornerPower qLo qHi (10454319/16777216:ℚ) (4725093738063,4725093738090) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16745775/16777216:ℚ) (9970313617815,9970313617819) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (15760081/16777216:ℚ) (9056285791273,9056285791282) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (11502895/16777216:ℚ) (5497996424007,5497996424032) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw88,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (20395517/33554432:ℚ) (4542626799304,4542626799331) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32978429/33554432:ℚ) (9729291052127,9729291052132) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (30984707/33554432:ℚ) (8813660922323,8813660922334) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (23541245/33554432:ℚ) (5702191991118,5702191991143) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw79,pw88,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw97.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00000011001 : Fin 3 → ℚ := ![(18577/524288:ℚ), (536743/2097152:ℚ), (-187813/262144:ℚ)]

private def mixed_00000011001 : ℚ := (741/32768:ℚ)

private def form_00000011001 : CornerBilinear := cornerBilinearOf 1 shift_00000011001 mixed_00000011001

private theorem check_00000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011001) (cross:=mixed_00000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011001) (ps:=profiles) box_00000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw19,pw41,pw98] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100 :=
  adaptiveCornerCheck_split box_0000001100 true check_00000011000 check_00000011001

private def box_0000001101 : RayRectangle := box_000000110.half false true

private def pw99 := cornerPower qLo qHi (19882481/33554432:ℚ) (4362855284855,4362855284882) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (32465393/33554432:ℚ) (9490491669901,9490491669908) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (30449167/33554432:ℚ) (8573438519510,8573438519522) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (24076785/33554432:ℚ) (5909155809476,5909155809500) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw88,![pw99,pw100,pw101,pw102]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw97.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000001101 : Fin 3 → ℚ := ![(17967/524288:ℚ), (1059121/4194304:ℚ), (-1514489/2097152:ℚ)]

private def mixed_0000001101 : ℚ := (1343/65536:ℚ)

private def form_0000001101 : CornerBilinear := cornerBilinearOf 1 shift_0000001101 mixed_0000001101

private theorem check_0000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001101) (cross:=mixed_0000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001101) (ps:=profiles) box_0000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt11 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw19,pw41,pw104] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_split box_000000110 false check_0000001100 check_0000001101

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private def box_000000111000 : RayRectangle := box_00000011100.half false false

private theorem check_000000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111000 :=
  adaptiveCornerCheck_omitted (r:=box_000000111000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(5226462785597,5226462785623),
    (8138039096533,8138039096566),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000111001 : RayRectangle := box_00000011100.half false true

private def pw105 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (20652067/33554432:ℚ) (4633525034282,4633525034309) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33234979/33554432:ℚ) (9849525306822,9849525306826) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31252445/33554432:ℚ) (8934674155339,8934674155349) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (23273507/33554432:ℚ) (5599746684627,5599746684651) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw105,pw88,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw111 := cornerPower qLo qHi (294361/524288:ℚ) (4005588288757,4005588288785) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (523737/524288:ℚ) (9983347971782,9983347971785) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (483879/524288:ℚ) (8806245211487,8806245211497) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (335321/524288:ℚ) (4924297155927,4924297155954) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw105,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (18583047/33554432:ℚ) (3919641723632,3919641723660) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (33263111/33554432:ℚ) (9862742735806,9862742735810) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (30700025/33554432:ℚ) (8685658609599,8685658609611) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (21728775/33554432:ℚ) (5022204101651,5022204101677) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw79,pw110,![pw115,pw116,pw117,pw118]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw119.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111001 : Fin 3 → ℚ := ![(2631/65536:ℚ), (4454073/16777216:ℚ), (-183825/262144:ℚ)]

private def mixed_000000111001 : ℚ := (493/16384:ℚ)

private def form_000000111001 : CornerBilinear := cornerBilinearOf 1 shift_000000111001 mixed_000000111001

private theorem check_000000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111001) (cross:=mixed_000000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111001) (ps:=profiles) box_000000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw19,pw16,pw103] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011100 :=
  adaptiveCornerCheck_split box_00000011100 false check_000000111000 check_000000111001

private def box_00000011101 : RayRectangle := box_0000001110.half true true

private theorem check_00000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011101 :=
  adaptiveCornerCheck_omitted (r:=box_00000011101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110 :=
  adaptiveCornerCheck_split box_0000001110 true check_00000011100 check_00000011101

private def box_0000001111 : RayRectangle := box_000000111.half false true

private def box_00000011110 : RayRectangle := box_0000001111.half true false

private def pw120 := cornerPower qLo qHi (2258879/4194304:ℚ) (3749855080195,3749855080223) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4093887/4194304:ℚ) (9623205713765,9623205713770) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (3770433/4194304:ℚ) (8446287932757,8446287932769) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2783167/4194304:ℚ) (5220179871731,5220179871757) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw110,![pw120,pw121,pw122,pw123]⟩

private def shift_00000011110 : Fin 3 → ℚ := ![(10731/262144:ℚ), (4466079/16777216:ℚ), (-734285/1048576:ℚ)]

private def mixed_00000011110 : ℚ := (1021/32768:ℚ)

private def form_00000011110 : CornerBilinear := cornerBilinearOf 1 shift_00000011110 mixed_00000011110

private theorem check_00000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011110) (cross:=mixed_00000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011110) (ps:=profiles) box_00000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw19,pw16,pw103] (by decide +kernel) (gx:=gap12Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00000011111 : RayRectangle := box_0000001111.half true true

private def box_000000111110 : RayRectangle := box_00000011111.half false false

private def box_0000001111100 : RayRectangle := box_000000111110.half true false

private def pw124 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4420115/8388608:ℚ) (3622214367774,3622214367802) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (8352275/8388608:ℚ) (9931438627207,9931438627210) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7638509/8388608:ℚ) (8620285627701,8620285627712) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5206547/8388608:ℚ) (4695595717239,4695595717266) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw79,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (18327023/33554432:ℚ) (3834396082143,3834396082170) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33007087/33554432:ℚ) (9742694806382,9742694806387) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (30431761/33554432:ℚ) (8565672026261,8565672026273) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (21997039/33554432:ℚ) (5120832788306,5120832788332) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw129,pw110,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (17424743/33554432:ℚ) (3539531713912,3539531713940) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (33153383/33554432:ℚ) (9811225579925,9811225579929) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (30285465/33554432:ℚ) (8500498034719,8500498034731) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (21094759/33554432:ℚ) (4791932271469,4791932271495) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw129,pw124,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-57/64:ℚ) pw138.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw139.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0000001111100 : Fin 3 → ℚ := ![(5823/131072:ℚ), (4584813/16777216:ℚ), (-360493/524288:ℚ)]

private def mixed_0000001111100 : ℚ := (307/8192:ℚ)

private def form_0000001111100 : CornerBilinear := cornerBilinearOf 1 shift_0000001111100 mixed_0000001111100

private theorem check_0000001111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111100) (cross:=mixed_0000001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111100) (ps:=profiles) box_0000001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw19,pw16,pw140] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0000001111101 : RayRectangle := box_000000111110.half true true

private theorem check_0000001111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111101 :=
  adaptiveCornerCheck_omitted (r:=box_0000001111101) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(4653920894091,4653920894118),
    (7706736735661,7706736735700),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111110 :=
  adaptiveCornerCheck_split box_000000111110 true check_0000001111100 check_0000001111101

private def box_000000111111 : RayRectangle := box_00000011111.half false true

private def pw141 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw142 := cornerPower qLo qHi (8262571/16777216:ℚ) (3254303841469,3254303841497) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16651179/16777216:ℚ) (9881193319944,9881193319948) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15068245/16777216:ℚ) (8434319552153,8434319552166) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (10097579/16777216:ℚ) (4472100864518,4472100864545) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw129,pw141,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (16269825/33554432:ℚ) (3174973302340,3174973302367) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33047041/33554432:ℚ) (9761393224267,9761393224272) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (29867519/33554432:ℚ) (8315320021264,8315320021277) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (20464129/33554432:ℚ) (4566871583155,4566871583182) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw141,![pw146,pw147,pw148,pw149]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw150.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111111 : Fin 3 → ℚ := ![(12219/262144:ℚ), (4641585/16777216:ℚ), (-714887/1048576:ℚ)]

private def mixed_000000111111 : ℚ := (337/8192:ℚ)

private def form_000000111111 : CornerBilinear := cornerBilinearOf 1 shift_000000111111 mixed_000000111111

private theorem check_000000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111111) (cross:=mixed_000000111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111111) (ps:=profiles) box_000000111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw19,pw16,pw78] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011111 :=
  adaptiveCornerCheck_split box_00000011111 false check_000000111110 check_000000111111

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

private def pw151 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw151,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (21474559/33554432:ℚ) (4929395140977,4929395141004) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (29863167/33554432:ℚ) (8313399720794,8313399720807) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (28857089/33554432:ℚ) (7873885957973,7873885957989) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw154,pw155,pw156,pw155]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(51307/2097152:ℚ), (3840851/16777216:ℚ), (-1580835/2097152:ℚ)]

private def mixed_0000010 : ℚ := (1887/262144:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw41,pw41,pw157] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw158 := cornerPower qLo qHi (14229315/33554432:ℚ) (2567420606929,2567420606956) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31006531/33554432:ℚ) (8823502205751,8823502205761) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (27713725/33554432:ℚ) (7385177840222,7385177840240) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (22617923/33554432:ℚ) (5351806571509,5351806571534) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw44,pw141,![pw158,pw159,pw160,pw161]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw150.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(22489/524288:ℚ), (4472867/16777216:ℚ), (-1475499/2097152:ℚ)]

private def mixed_0000011 : ℚ := (16657/524288:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw19,pw16,pw43] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw162 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw141,pw0,![pw162,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (5081681/16777216:ℚ) (1506121969798,1506121969820) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (13470289/16777216:ℚ) (7061304635862,7061304635882) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (11695535/16777216:ℚ) (5644645710789,5644645710814) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw165,pw166,pw167,pw166]⟩

private def pw168 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw150.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(380825/2097152:ℚ), (6084707/16777216:ℚ), (-4335357/8388608:ℚ)]

private def mixed_00001 : ℚ := (633299/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw43,pw169] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_omitted (r:=box_000100000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001 : RayRectangle := box_00010000.half false true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3499936163738,3499936163766),
    (7371682281898,7371682281942),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3499936163738,3499936163766),
    (7142184228789,7142184228836),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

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

private def box_00010010 : RayRectangle := box_0001001.half false false

private def box_000100100 : RayRectangle := box_00010010.half true false

private def box_0001001000 : RayRectangle := box_000100100.half false false

private def box_00010010000 : RayRectangle := box_0001001000.half true false

private def pw170 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower qLo qHi (14480281/33554432:ℚ) (2639560597668,2639560597694) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33354649/33554432:ℚ) (9905795846586,9905795846590) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (29559911/33554432:ℚ) (8179993048759,8179993048773) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (18674585/33554432:ℚ) (3950287786149,3950287786177) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw170,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3939837/8388608:ℚ) (3018539400981,3018539401008) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (8134141/8388608:ℚ) (9523488209345,9523488209351) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (7332355/8388608:ℚ) (8079130457900,8079130457914) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5250557/8388608:ℚ) (4758659844987,4758659845014) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw175,pw141,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (13971625/33554432:ℚ) (2494118361202,2494118361228) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (32845993/33554432:ℚ) (9667437365263,9667437365268) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (29019991/33554432:ℚ) (7944452351330,7944452351345) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (19214505/33554432:ℚ) (4132832312247,4132832312275) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw175,pw170,![pw180,pw181,pw182,pw183]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw104.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw184 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw184.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010010000 : Fin 3 → ℚ := ![(28379/524288:ℚ), (4845237/16777216:ℚ), (-172495/262144:ℚ)]

private def mixed_00010010000 : ℚ := (1821/32768:ℚ)

private def form_00010010000 : CornerBilinear := cornerBilinearOf 1 shift_00010010000 mixed_00010010000

private theorem check_00010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010000) (cross:=mixed_00010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010000) (ps:=profiles) box_00010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw19,pw43,pw140] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_00010010001 : RayRectangle := box_0001001000.half true true

private theorem check_00010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010010001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001000 :=
  adaptiveCornerCheck_split box_0001001000 true check_00010010000 check_00010010001

private def box_0001001001 : RayRectangle := box_000100100.half false true

private def pw185 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw186 := cornerPower qLo qHi (12197921/33554432:ℚ) (2011249366261,2011249366286) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33169441/33554432:ℚ) (9818758569583,9818758569587) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28696543/33554432:ℚ) (7804567758972,7804567758988) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (17440801/33554432:ℚ) (3544703099261,3544703099289) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw175,pw185,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (15249093/33554432:ℚ) (2865108191003,2865108191030) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32026309/33554432:ℚ) (9287858724795,9287858724802) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (28791099/33554432:ℚ) (7845366382426,7845366382442) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (21540549/33554432:ℚ) (4953425291518,4953425291544) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw26,pw141,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (11692113/33554432:ℚ) (1880676086870,1880676086894) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (32663633/33554432:ℚ) (9582505394567,9582505394573) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (28153775/33554432:ℚ) (7571899603826,7571899603843) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (17983569/33554432:ℚ) (3721130131875,3721130131902) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw26,pw185,![pw194,pw195,pw196,pw197]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw42.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw198.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw198 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001001 : Fin 3 → ℚ := ![(31821/524288:ℚ), (4994247/16777216:ℚ), (-672103/1048576:ℚ)]

private def mixed_0001001001 : ℚ := (4447/65536:ℚ)

private def form_0001001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001001 mixed_0001001001

private theorem check_0001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001001) (cross:=mixed_0001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001001) (ps:=profiles) box_0001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw19,pw18,pw140] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_split box_000100100 false check_0001001000 check_0001001001

private def box_000100101 : RayRectangle := box_00010010.half true true

private def box_0001001010 : RayRectangle := box_000100101.half false false

private theorem check_0001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001010 :=
  adaptiveCornerCheck_omitted (r:=box_0001001010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2851796025968,2851796025995),
    (6907329645557,6907329645606),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001001011 : RayRectangle := box_000100101.half false true

private theorem check_0001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001011 :=
  adaptiveCornerCheck_omitted (r:=box_0001001011) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3169748692871,3169748692899),
    (7142184228789,7142184228836),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_split box_000100101 false check_0001001010 check_0001001011

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 true check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half false true

private def box_000100110 : RayRectangle := box_00010011.half true false

private def pw199 := cornerPower qLo qHi (5341043/16777216:ℚ) (1629764799938,1629764799961) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (15826803/16777216:ℚ) (9117129662719,9117129662728) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (13533325/16777216:ℚ) (7113750265509,7113750265528) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (9535347/16777216:ℚ) (4083913382584,4083913382612) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw44,pw185,![pw199,pw200,pw201,pw202]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw54.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100110 : Fin 3 → ℚ := ![(33901/524288:ℚ), (5048327/16777216:ℚ), (-1333065/2097152:ℚ)]

private def mixed_000100110 : ℚ := (9751/131072:ℚ)

private def form_000100110 : CornerBilinear := cornerBilinearOf 1 shift_000100110 mixed_000100110

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100110) (cross:=mixed_000100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100110) (ps:=profiles) box_000100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt31 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw203,pw19,pw18,pw78] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_000100111 : RayRectangle := box_00010011.half true true

private def pw204 := cornerPower qLo qHi (8205697/33554432:ℚ) (1072957173514,1072957173533) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33371521/33554432:ℚ) (9913738814354,9913738814357) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (27445887/33554432:ℚ) (7272373387768,7272373387787) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (14497153/33554432:ℚ) (2644436872329,2644436872355) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw26,pw168,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (3606651/16777216:ℚ) (874689734381,874689734398) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16189563/16777216:ℚ) (9450552967199,9450552967206) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (13170565/16777216:ℚ) (6813902112212,6813902112233) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7800955/16777216:ℚ) (2970883733215,2970883733242) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw44,pw168,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw212.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw212 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(91445/1048576:ℚ), (2783689/8388608:ℚ), (-72503/131072:ℚ)]

private def mixed_000100111 : ℚ := (551/4096:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw19,pw104,pw213] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 true check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 false check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_omitted (r:=box_00010100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101 : RayRectangle := box_0001010.half false true

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_omitted (r:=box_00010101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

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

private def pw214 := cornerPower qLo qHi (3319961/33554432:ℚ) (255693607616,255693607626) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (28485785/33554432:ℚ) (7713913653973,7713913653990) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (21845863/33554432:ℚ) (5065165056512,5065165056538) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (20097177/33554432:ℚ) (4437760249968,4437760249995) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw141,pw168,![pw214,pw215,pw216,pw217]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw212.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw212 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110 : Fin 3 → ℚ := ![(473575/4194304:ℚ), (2906159/8388608:ℚ), (-2303873/4194304:ℚ)]

private def mixed_000110 : ℚ := (43153/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt42 pt33 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw184,pw41,pw104,pw42] (by decide +kernel) (gx:=gap20Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def pw218 := cornerPower qLo qHi (3873287/33554432:ℚ) (326458419513,326458419523) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (33233415/33554432:ℚ) (9848790675140,9848790675144) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (25486841/33554432:ℚ) (6466983840138,6466983840160) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (12261895/33554432:ℚ) (2027993697328,2027993697353) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw44,pw62,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (5247069/33554432:ℚ) (528183376825,528183376839) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (30412893/33554432:ℚ) (8557256128581,8557256128593) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (24113059/33554432:ℚ) (5923272492960,5923272492984) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (17829981/33554432:ℚ) (3670885719902,3670885719930) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw88,pw168,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (1008477/16777216:ℚ) (116058074284,116058074290) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (15688541/16777216:ℚ) (8991215573919,8991215573929) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (11574435/16777216:ℚ) (5552290672318,5552290672343) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (7299933/16777216:ℚ) (2674194139331,2674194139358) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw88,pw62,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw230.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011100 : Fin 3 → ℚ := ![(350719/2097152:ℚ), (3415945/8388608:ℚ), (-583463/2097152:ℚ)]

private def mixed_00011100 : ℚ := (27475/65536:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw231,pw19,pw42,pw119] (by decide +kernel) (gx:=gap13Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw232 := cornerPower qLo qHi (86195/8388608:ℚ) (7059357104,7059357107) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7426227/8388608:ℚ) (8243679936278,8243679936292) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (5156685/8388608:ℚ) (4624521875714,4624521875741) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4280499/8388608:ℚ) (3442556597900,3442556597928) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw141,pw62,![pw232,pw233,pw234,pw235]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw150.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(84989/262144:ℚ), (8477855/16777216:ℚ), (141707/2097152:ℚ)]

private def mixed_00011101 : ℚ := (127467/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw16,pw103,pw97] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def pw237 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw238 := cornerPower qLo qHi (201289/16777216:ℚ) (9024969945,9024969948) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (16575927/16777216:ℚ) (9810508419974,9810508419978) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (10687049/16777216:ℚ) (4892895310865,4892895310892) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (6090167/16777216:ℚ) (2006655190123,2006655190148) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw88,pw237,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (2140023/33554432:ℚ) (127480710359,127480710366) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (31414409/33554432:ℚ) (9008174525287,9008174525297) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (18917239/33554432:ℚ) (4031951413153,4031951413181) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (14637193/33554432:ℚ) (2685038667487,2685038667514) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw141,pw237,![pw242,pw243,pw244,pw245]⟩

private def gap31Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw246 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_00011111 : Fin 3 → ℚ := ![(359707/2097152:ℚ), (7687413/16777216:ℚ), (-648735/2097152:ℚ)]

private def mixed_00011111 : ℚ := (-65271/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw246,pw19,pw103,pw139] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def pw247 := cornerPower qLo qHi (1667775/16777216:ℚ) (257599155134,257599155143) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (18444991/16777216:ℚ) (11620766131009,11620766131023) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (15109441/16777216:ℚ) (8470896581039,8470896581052) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw237,![pw247,pw248,pw249,pw247]⟩

private def pw250 := cornerPower qLo qHi (446739/33554432:ℚ) (10643688094,10643688097) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (38195475/33554432:ℚ) (12279288347472,12279288347492) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (28913389/33554432:ℚ) (7898247886876,7898247886891) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw250,pw251,pw252,pw250]⟩

private def pw253 := cornerPower qLo qHi (1603153/33554432:ℚ) (80653140105,80653140110) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (35157585/33554432:ℚ) (10767771548393,10767771548401) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (27756975/33554432:ℚ) (7403453341664,7403453341682) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (5797457/33554432:ℚ) (618652126769,618652126784) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw237,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (5291/262144:ℚ) (20581884516,20581884520) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (289621/262144:ℚ) (11711519007681,11711519007696) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (201899/262144:ℚ) (6610832179880,6610832179901) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (27477/262144:ℚ) (280167218953,280167218963) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw62,![pw257,pw258,pw259,pw260]⟩

private def gap32Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100000 : Fin 3 → ℚ := ![(364755/2097152:ℚ), (3126795/8388608:ℚ), (4075621/2097152:ℚ)]

private def mixed_00100000 : ℚ := (304205/131072:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw261,pw43,pw236] (by decide +kernel) (gx:=gap1Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw262 := cornerPower qLo qHi (1842453/33554432:ℚ) (100551141848,100551141854) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (40100587/33554432:ℚ) (13264088970879,13264088970908) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (27008277/33554432:ℚ) (7089449441397,7089449441416) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw168,![pw262,pw263,pw264,pw262]⟩

private def pw265 := cornerPower qLo qHi (2369111/33554432:ℚ) (149777805533,149777805541) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (35379625/33554432:ℚ) (10875755145760,10875755145769) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (23340631/33554432:ℚ) (5625366112239,5625366112264) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (6019497/33554432:ℚ) (656624864372,656624864387) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw44,pw62,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (5616729/33554432:ℚ) (588365002108,588365002123) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (36326311/33554432:ℚ) (11340596135470,11340596135482) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (22393945/33554432:ℚ) (5268051596410,5268051596435) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (2771879/33554432:ℚ) (192098621226,192098621234) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw44,pw168,![pw269,pw270,pw271,pw272]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw230.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_0010001 : Fin 3 → ℚ := ![(146055/262144:ℚ), (12083451/16777216:ℚ), (-251609/131072:ℚ)]

private def mixed_0010001 : ℚ := (-479213/262144:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw273,pw18,pw236] (by decide +kernel) (gx:=gap7Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw274 := cornerPower qLo qHi (4180711/16777216:ℚ) (1105409207713,1105409207732) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (20985113/16777216:ℚ) (14257544969425,14257544969462) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (12569319/16777216:ℚ) (6327509253350,6327509253372) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw141,![pw274,pw275,pw276,pw274]⟩

private def pw277 := cornerPower qLo qHi (3144437/8388608:ℚ) (2111411980277,2111411980302) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (9438475/8388608:ℚ) (12055049220663,12055049220681) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (5241589/8388608:ℚ) (4745783968158,4745783968185) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1047285/8388608:ℚ) (369647891562,369647891574) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw44,pw141,![pw277,pw278,pw279,pw280]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw212.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw212 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(431039/2097152:ℚ), (2031207/4194304:ℚ), (-4092865/4194304:ℚ)]

private def mixed_001001 : ℚ := (-221025/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw281,pw42,pw212] (by decide +kernel) (gx:=gap7Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_omitted (r:=box_0010100) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010101 : RayRectangle := box_001010.half true true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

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

private def pw282 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw282,pw283,pw282,pw282]⟩

private def pw284 := cornerPower qLo qHi (27316683/33554432:ℚ) (7218186391986,7218186392005) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (39792181/33554432:ℚ) (13102768510861,13102768510888) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (18928075/33554432:ℚ) (4035612569500,4035612569527) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw284,pw285,pw286,pw286]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw150.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw287 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(426485/4194304:ℚ), (3817473/8388608:ℚ), (-961981/1048576:ℚ)]

private def mixed_00110 : ℚ := (-448507/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw287,pw54,pw78] (by decide +kernel) (gx:=gap7Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw288 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw168,pw0,![pw288,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (1429011/8388608:ℚ) (604939180169,604939180184) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (5623315/8388608:ℚ) (5305129560220,5305129560245) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (4862445/8388608:ℚ) (4213326276681,4213326276708) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (7720467/8388608:ℚ) (8767341430081,8767341430092) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw168,pw141,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01000 : Fin 3 → ℚ := ![(-294257/2097152:ℚ), (3384379/16777216:ℚ), (-6272955/8388608:ℚ)]

private def mixed_01000 : ℚ := (-83875/524288:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw42,pw98,pw295] (by decide +kernel) (gx:=gap28Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw296 := cornerPower qLo qHi (6243533/33554432:ℚ) (695778509401,695778509416) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (27310899/33554432:ℚ) (7215764133377,7215764133396) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (14632141/33554432:ℚ) (2683569973786,2683569973812) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (18922291/33554432:ℚ) (4033658178406,4033658178433) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw168,pw237,![pw296,pw297,pw298,pw299]⟩

private def gap36Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw300 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(45397/2097152:ℚ), (6430173/16777216:ℚ), (-3227161/8388608:ℚ)]

private def mixed_01001 : ℚ := (1343/8192:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt49 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw16,pw103,pw16] (by decide +kernel) (gx:=gap28Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw301 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw237,pw0,![pw301,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (5367595/16777216:ℚ) (1642624939143,1642624939166) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (11409621/16777216:ℚ) (5427503664918,5427503664943) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw237,pw237,![pw304,pw305,pw304,pw305]⟩

private def gap37Cap : ℚ := 4*(pw62.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw306 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-297353/4194304:ℚ), (3021013/8388608:ℚ), (-9900261/16777216:ℚ)]

private def mixed_0101 : ℚ := (-391837/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw104,pw140,pw306] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw307 := cornerPower qLo qHi (5424069/33554432:ℚ) (556700422008,556700422022) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (32324667/33554432:ℚ) (9425372313047,9425372313054) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (18006981/33554432:ℚ) (3728811202949,3728811202976) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (11353147/33554432:ℚ) (1794995417131,1794995417155) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw141,pw62,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (4127935/33554432:ℚ) (361124633606,361124633617) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (29426497/33554432:ℚ) (8121554937180,8121554937194) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (16710847/33554432:ℚ) (3312457680876,3312457680904) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (16843585/33554432:ℚ) (3354257349188,3354257349216) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw185,pw237,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (7567723/33554432:ℚ) (943779546269,943779546287) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (30181013/33554432:ℚ) (8454077797596,8454077797608) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (15956331/33554432:ℚ) (3078558357358,3078558357386) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (13403797/33554432:ℚ) (2335379670865,2335379670891) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw185,pw62,![pw315,pw316,pw317,pw318]⟩

private def shift_01100000 : Fin 3 → ℚ := ![(13655/262144:ℚ), (6685545/16777216:ℚ), (-904931/1048576:ℚ)]

private def mixed_01100000 : ℚ := (-77871/131072:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw41,pw213,pw139] (by decide +kernel) (gx:=gap25Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw319 := cornerPower qLo qHi (11127463/33554432:ℚ) (1738770683066,1738770683089) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (30815577/33554432:ℚ) (8737531216667,8737531216678) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (15321767/33554432:ℚ) (2886780222088,2886780222115) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (9844057/33554432:ℚ) (1431816532812,1431816532834) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw185,pw168,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (13418987/33554432:ℚ) (2339575814278,2339575814304) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (28524053/33554432:ℚ) (7730344953647,7730344953663) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (11746837/33554432:ℚ) (1894646574168,1894646574192) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw323,pw324,pw323,pw325]⟩

private def gap39Cap : ℚ := 4*(pw62.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw326 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0110001 : Fin 3 → ℚ := ![(-9223/1048576:ℚ), (6302487/16777216:ℚ), (-1666501/2097152:ℚ)]

private def mixed_0110001 : ℚ := (-87963/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw16,pw150,pw213] (by decide +kernel) (gx:=gap27Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def pw327 := cornerPower qLo qHi (20738387/33554432:ℚ) (4664258299420,4664258299447) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (29593261/33554432:ℚ) (8194625190713,8194625190727) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (12349779/33554432:ℚ) (2051079573847,2051079573872) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (4427437/33554432:ℚ) (403525462961,403525462972) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw168,pw141,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (12791019/16777216:ℚ) (6505310587641,6505310587663) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (12374805/16777216:ℚ) (6173013529088,6173013529111) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (4402411/16777216:ℚ) (1199748816690,1199748816710) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (3986197/16777216:ℚ) (1025009762833,1025009762851) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw237,pw141,![pw331,pw332,pw333,pw334]⟩

private def gap40Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-297353/4194304:ℚ), (3021013/8388608:ℚ), (-50455/65536:ℚ)]

private def mixed_01110 : ℚ := (-175997/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt71 pt65 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw43,pw184,pw78] (by decide +kernel) (gx:=gap37Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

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

private def pw335 := cornerPower qLo qHi (20445875/16777216:ℚ) (13681250061889,13681250061921) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (13108557/16777216:ℚ) (6763126009586,6763126009607) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (3668659/16777216:ℚ) (898644387230,898644387247) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw237,pw0,![pw335,pw336,pw337,pw337]⟩

private def pw338 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw339 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw338,pw338,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw340,pw341,pw341,pw341]⟩

private def gap41Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw342 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw343 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-6313077/33554432:ℚ), (8604969/33554432:ℚ), (-23279605/33554432:ℚ)]

private def mixed_1 : ℚ := (-7930925/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw342,pw42,pw139,pw343] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001011Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)], ![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)], ![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(3965348441/8388608000:ℚ), (801014413/2097152000:ℚ), (1219201907/8388608000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(247836271/524288000:ℚ), (3310462831/8388608000:ℚ), (1112764833/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(497319787/1048576000:ℚ), (3190854087/8388608000:ℚ), (1219195617/8388608000:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)], ![(813399703/1677721600:ℚ), (3182887477/8388608000:ℚ), (142340251/1048576000:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(20332571/41943040:ℚ), (3209495437/8388608000:ℚ), (1112598363/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001101Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001011Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

