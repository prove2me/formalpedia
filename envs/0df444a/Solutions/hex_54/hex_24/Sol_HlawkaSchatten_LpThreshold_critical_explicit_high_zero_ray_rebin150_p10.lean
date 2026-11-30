-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:48:29.083435+00:00
-- url     : https://prove2.me/submissions/7b997942-a4bc-4586-9aea-ad59df608bad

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

namespace HlawkaExplicitHighZeroBox10010101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)]⟩,
  ⟨![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)]⟩,
  ⟨![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (31144057/33554432:ℚ) (8885611173002,8885611173013) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33241209/33554432:ℚ) (9852451821721,9852451821725) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33867655/33554432:ℚ) (10148356075984,10148356075988) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (15314433/16777216:ℚ) (8653771273782,8653771273794) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16363009/16777216:ℚ) (9611529325260,9611529325266) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16667135/16777216:ℚ) (9896204993527,9896204993530) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (15838721/16777216:ℚ) (9128013522511,9128013522520) (by decide +kernel)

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

private def shift_00000000000 : Fin 3 → ℚ := ![(9757/524288:ℚ), (3991251/16777216:ℚ), (-390509/524288:ℚ)]

private def mixed_00000000000 : ℚ := (11/8192:ℚ)

private def form_00000000000 : CornerBilinear := cornerBilinearOf 1 shift_00000000000 mixed_00000000000

private theorem check_00000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000000) (cross:=mixed_00000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000000) (ps:=profiles) box_00000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00000000001 : RayRectangle := box_0000000000.half true true

private def pw21 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw22 := cornerPower qLo qHi (3664835/4194304:ℚ) (8074441914933,8074441914947) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (4189123/4194304:ℚ) (9980428878220,9980428878223) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4199485/4194304:ℚ) (10019585268454,10019585268457) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (7200907/8388608:ℚ) (7850778231266,7850778231282) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8249483/8388608:ℚ) (9738412142349,9738412142354) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (8265589/8388608:ℚ) (9768564131101,9768564131105) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (7463051/8388608:ℚ) (8308563071818,8308563071831) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw21,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000000001 : Fin 3 → ℚ := ![(5591/262144:ℚ), (2060613/8388608:ℚ), (-772353/1048576:ℚ)]

private def mixed_00000000001 : ℚ := (139/32768:ℚ)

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

private def pw33 := cornerPower qLo qHi (14144291/16777216:ℚ) (7629444529879,7629444529896) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16241443/16777216:ℚ) (9498597915685,9498597915692) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16264413/16777216:ℚ) (9519898643978,9519898643984) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (15192867/16777216:ℚ) (8545147468096,8545147468108) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw21,![pw33,pw34,pw35,pw36]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000001 : Fin 3 → ℚ := ![(2643/131072:ℚ), (1015569/4194304:ℚ), (-776577/1048576:ℚ)]

private def mixed_0000000001 : ℚ := (95/32768:ℚ)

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

private def pw38 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (29061153/33554432:ℚ) (7962319787856,7962319787872) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33255457/33554432:ℚ) (9859145962563,9859145962567) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33329119/33554432:ℚ) (9893781350542,9893781350546) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29585441/33554432:ℚ) (8191193339536,8191193339550) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw38,pw21,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw44 := cornerPower qLo qHi (27241959/33554432:ℚ) (7186916131835,7186916131854) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (33533415/33554432:ℚ) (9990074320482,9990074320485) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33051161/33554432:ℚ) (9763322131191,9763322131195) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (27766247/33554432:ℚ) (7407373440807,7407373440825) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw38,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (1686535/2097152:ℚ) (7079584765888,7079584765908) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2079751/2097152:ℚ) (9868808159111,9868808159115) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2049017/2097152:ℚ) (9638660591706,9638660591711) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1752071/2097152:ℚ) (7520539017511,7520539017529) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw53.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000000001001 : Fin 3 → ℚ := ![(6383/262144:ℚ), (2128355/8388608:ℚ), (-95335/131072:ℚ)]

private def mixed_000000001001 : ℚ := (63/8192:ℚ)

private def form_000000001001 : CornerBilinear := cornerBilinearOf 1 shift_000000001001 mixed_000000001001

private theorem check_000000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001001) (cross:=mixed_000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001001) (ps:=profiles) box_000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw19,pw19,pw54] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw55 := cornerPower qLo qHi (13234887/16777216:ℚ) (6866721030891,6866721030912) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16380615/16777216:ℚ) (9627925617312,9627925617317) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16125241/16777216:ℚ) (9391110697352,9391110697359) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (14283463/16777216:ℚ) (7748768844185,7748768844201) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw55,pw56,pw57,pw58]⟩

private def shift_00000000110 : Fin 3 → ℚ := ![(6441/262144:ℚ), (2130153/8388608:ℚ), (-11913/16384:ℚ)]

private def mixed_00000000110 : ℚ := (65/8192:ℚ)

private def form_00000000110 : CornerBilinear := cornerBilinearOf 1 shift_00000000110 mixed_00000000110

private theorem check_00000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000110) (cross:=mixed_00000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000110) (ps:=profiles) box_00000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw19,pw19,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00000000111 : RayRectangle := box_0000000011.half true true

private def box_000000001110 : RayRectangle := box_00000000111.half false false

private def box_0000000011100 : RayRectangle := box_000000001110.half true false

private def pw59 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (26077499/33554432:ℚ) (6706131082677,6706131082698) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33417531/33554432:ℚ) (9935411251740,9935411251743) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32642757/33554432:ℚ) (9572800302336,9572800302341) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (27126075/33554432:ℚ) (7138520550044,7138520550064) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw59,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (26727165/33554432:ℚ) (6972852281404,6972852281424) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33018621/33554432:ℚ) (9748091344159,9748091344163) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (32517379/33554432:ℚ) (9514589433959,9514589433965) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (28300029/33554432:ℚ) (7634338302757,7634338302774) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw64,pw43,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (25820193/33554432:ℚ) (6601558426501,6601558426523) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33160225/33554432:ℚ) (9814434978714,9814434978719) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (32375775/33554432:ℚ) (9449002822028,9449002822035) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (27393057/33554432:ℚ) (7250198886423,7250198886442) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw64,pw59,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw73.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000000011100 : Fin 3 → ℚ := ![(7063/262144:ℚ), (136349/524288:ℚ), (-377255/524288:ℚ)]

private def mixed_0000000011100 : ℚ := (89/8192:ℚ)

private def form_0000000011100 : CornerBilinear := cornerBilinearOf 1 shift_0000000011100 mixed_0000000011100

private theorem check_0000000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000011100) (cross:=mixed_0000000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000011100) (ps:=profiles) box_0000000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw75] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def pw76 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw77 := cornerPower qLo qHi (12457491/16777216:ℚ) (6238515892823,6238515892846) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16651795/16777216:ℚ) (9881772707028,9881772707032) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (16116205/16777216:ℚ) (9382771298048,9382771298055) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (13243923/16777216:ℚ) (6874153123064,6874153123084) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw64,pw76,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (12328895/16777216:ℚ) (6136754731267,6136754731290) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (16523199/16777216:ℚ) (9761092196386,9761092196391) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15982657/16777216:ℚ) (9259837966212,9259837966220) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (13377471/16777216:ℚ) (6984341589453,6984341589473) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw85.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001111 : Fin 3 → ℚ := ![(1835/65536:ℚ), (2201479/8388608:ℚ), (-187867/262144:ℚ)]

private def mixed_000000001111 : ℚ := (199/16384:ℚ)

private def form_000000001111 : CornerBilinear := cornerBilinearOf 1 shift_000000001111 mixed_000000001111

private theorem check_000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001111) (cross:=mixed_000000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001111) (ps:=profiles) box_000000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw29] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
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

private def pw86 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw21,pw0,![pw86,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (23629103/33554432:ℚ) (5735958508546,5735958508570) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (32017711/33554432:ℚ) (9283906960440,9283906960448) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (30896849/33554432:ℚ) (8774083383758,8774083383769) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (27823407/33554432:ℚ) (7431556965988,7431556966006) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw21,pw76,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw85.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000001 : Fin 3 → ℚ := ![(12619/524288:ℚ), (2112271/8388608:ℚ), (-3065749/4194304:ℚ)]

private def mixed_00000001 : ℚ := (1783/262144:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw19,pw94] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw95 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw96 := cornerPower qLo qHi (12005805/16777216:ℚ) (5883823028621,5883823028645) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16724397/16777216:ℚ) (9950147262593,9950147262596) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16043603/16777216:ℚ) (9315865622211,9315865622219) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (12792237/16777216:ℚ) (6506292428875,6506292428897) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw64,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (5938637/8388608:ℚ) (5784298264257,5784298264281) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8297933/8388608:ℚ) (9829219066596,9829219066601) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7954995/8388608:ℚ) (9193198369965,9193198369973) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (6462925/8388608:ℚ) (6614330693161,6614330693182) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw95,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw104.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001010 : Fin 3 → ℚ := ![(1009/32768:ℚ), (2256439/8388608:ℚ), (-185577/262144:ℚ)]

private def mixed_0000001001010 : ℚ := (65/4096:ℚ)

private def form_0000001001010 : CornerBilinear := cornerBilinearOf 1 shift_0000001001010 mixed_0000001001010

private theorem check_0000001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001010) (cross:=mixed_0000001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001010) (ps:=profiles) box_0000001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw19,pw16,pw53] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def pw105 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw106 := cornerPower qLo qHi (22853253/33554432:ℚ) (5440330707771,5440330707797) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33339013/33554432:ℚ) (9898436858534,9898436858538) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31672699/33554432:ℚ) (9125847418698,9125847418707) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (24950405/33554432:ℚ) (6252579786072,6252579786095) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw105,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (12071715/16777216:ℚ) (5935101476246,5935101476270) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16266019/16777216:ℚ) (9521388591614,9521388591620) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (15715549/16777216:ℚ) (9015760732050,9015760732059) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (13644579/16777216:ℚ) (7206661989423,7206661989441) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw110,pw76,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (22339471/33554432:ℚ) (5247755221851,5247755221876) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (32825231/33554432:ℚ) (9657753765227,9657753765232) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31137905/33554432:ℚ) (8882829395791,8882829395801) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (25485199/33554432:ℚ) (6466323496912,6466323496934) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw110,pw105,![pw115,pw116,pw117,pw118]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw54.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw119.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011000 : Fin 3 → ℚ := ![(527/16384:ℚ), (2278921/8388608:ℚ), (-738621/1048576:ℚ)]

private def mixed_00000011000 : ℚ := (289/16384:ℚ)

private def form_00000011000 : CornerBilinear := cornerBilinearOf 1 shift_00000011000 mixed_00000011000

private theorem check_00000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011000) (cross:=mixed_00000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011000) (ps:=profiles) box_00000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw19,pw16,pw75] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_00000011001 : RayRectangle := box_0000001100.half true true

private def box_000000110010 : RayRectangle := box_00000011001.half false false

private def box_0000001100100 : RayRectangle := box_000000110010.half true false

private def pw120 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1372125/2097152:ℚ) (5104961621197,5104961621223) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2093021/2097152:ℚ) (9968797174273,9968797174277) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1970211/2097152:ℚ) (9057749448879,9057749448888) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1503197/2097152:ℚ) (5899187761912,5899187761936) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw120,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (22596355/33554432:ℚ) (5343720168270,5343720168296) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33082115/33554432:ℚ) (9777818712647,9777818712651) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31405309/33554432:ℚ) (9004038992358,9004038992368) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (25217795/33554432:ℚ) (6359117396028,6359117396051) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw125,pw105,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (21697281/33554432:ℚ) (5010671647271,5010671647298) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33231617/33554432:ℚ) (9847946155521,9847946155525) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31255807/33554432:ℚ) (8936197594390,8936197594399) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (24318721/33554432:ℚ) (6003544332891,6003544332914) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw125,pw120,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw134.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw135.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001100100 : Fin 3 → ℚ := ![(287/8192:ℚ), (4669303/16777216:ℚ), (-364225/524288:ℚ)]

private def mixed_0000001100100 : ℚ := (179/8192:ℚ)

private def form_0000001100100 : CornerBilinear := cornerBilinearOf 1 shift_0000001100100 mixed_0000001100100

private theorem check_0000001100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001100100) (cross:=mixed_0000001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001100100) (ps:=profiles) box_0000001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw19,pw16,pw74] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def pw136 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw137 := cornerPower qLo qHi (20800379/33554432:ℚ) (4686376084683,4686376084710) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (33383291/33554432:ℚ) (9919281263563,9919281263567) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31104133/33554432:ℚ) (8867564287381,8867564287391) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (23421819/33554432:ℚ) (5656411024315,5656411024340) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw125,pw136,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (20543889/33554432:ℚ) (4595115453046,4595115453073) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33126801/33554432:ℚ) (9798760353068,9798760353072) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (30836335/33554432:ℚ) (8746861793305,8746861793316) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (23689617/33554432:ℚ) (5759258656917,5759258656941) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw110,pw136,![pw141,pw142,pw143,pw144]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw54.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw145.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000110011 : Fin 3 → ℚ := ![(4797/131072:ℚ), (4717385/16777216:ℚ), (-362077/524288:ℚ)]

private def mixed_000000110011 : ℚ := (197/8192:ℚ)

private def form_000000110011 : CornerBilinear := cornerBilinearOf 1 shift_000000110011 mixed_000000110011

private theorem check_000000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110011) (cross:=mixed_000000110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110011) (ps:=profiles) box_000000110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw19,pw18,pw74] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011001 :=
  adaptiveCornerCheck_split box_00000011001 false check_000000110010 check_000000110011

private theorem check_0000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001100 :=
  adaptiveCornerCheck_split box_0000001100 true check_00000011000 check_00000011001

private def box_0000001101 : RayRectangle := box_000000110.half false true

private def pw146 := cornerPower qLo qHi (20030975/33554432:ℚ) (4414612964844,4414612964871) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (32613887/33554432:ℚ) (9559384842226,9559384842232) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30300673/33554432:ℚ) (8507264548905,8507264548917) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (24225279/33554432:ℚ) (5967023598488,5967023598512) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw21,pw136,![pw146,pw147,pw148,pw149]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw145.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001101 : Fin 3 → ℚ := ![(18439/524288:ℚ), (4653779/16777216:ℚ), (-365353/524288:ℚ)]

private def mixed_0000001101 : ℚ := (1413/65536:ℚ)

private def form_0000001101 : CornerBilinear := cornerBilinearOf 1 shift_0000001101 mixed_0000001101

private theorem check_0000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001101) (cross:=mixed_0000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001101) (ps:=profiles) box_0000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt28 pt18 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw19,pw18,pw75] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw150 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw151 := cornerPower qLo qHi (18757591/33554432:ℚ) (3978153497957,3978153497984) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33437655/33554432:ℚ) (9944895900858,9944895900862) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (30525481/33554432:ℚ) (8607520196709,8607520196720) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (21903319/33554432:ℚ) (5086295694239,5086295694266) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw110,pw150,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (18245747/33554432:ℚ) (3807479350080,3807479350108) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32925811/33554432:ℚ) (9704698601982,9704698601987) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (29988749/33554432:ℚ) (8368877965439,8368877965452) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (22440051/33554432:ℚ) (5285252735974,5285252735999) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw21,pw150,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw159.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011110 : Fin 3 → ℚ := ![(11037/262144:ℚ), (4893919/16777216:ℚ), (-176673/262144:ℚ)]

private def mixed_00000011110 : ℚ := (535/16384:ℚ)

private def form_00000011110 : CornerBilinear := cornerBilinearOf 1 shift_00000011110 mixed_00000011110

private theorem check_00000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011110) (cross:=mixed_00000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011110) (ps:=profiles) box_00000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw19,pw18,pw85] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

private def pw160 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (18501651/33554432:ℚ) (3892465166926,3892465166953) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (33181715/33554432:ℚ) (9824517880677,9824517880681) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (30257133/33554432:ℚ) (8487897543143,8487897543155) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (22171667/33554432:ℚ) (5185415365105,5185415365130) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw160,pw150,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw166 := cornerPower qLo qHi (16726419/33554432:ℚ) (3317351338677,3317351338705) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33503635/33554432:ℚ) (9976016377205,9976016377208) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (29935213/33554432:ℚ) (8345210763331,8345210763344) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (20396435/33554432:ℚ) (4542950869976,4542950870003) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw160,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (1029451/2097152:ℚ) (3237488131744,3237488131771) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2078027/2097152:ℚ) (9855845195616,9855845195620) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1854133/2097152:ℚ) (8226628780770,8226628780784) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1291595/2097152:ℚ) (4638309890050,4638309890077) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw21,pw165,![pw170,pw171,pw172,pw173]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw29.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw174.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111111 : Fin 3 → ℚ := ![(12549/262144:ℚ), (317179/1048576:ℚ), (-686699/1048576:ℚ)]

private def mixed_000000111111 : ℚ := (701/16384:ℚ)

private def form_000000111111 : CornerBilinear := cornerBilinearOf 1 shift_000000111111 mixed_000000111111

private theorem check_000000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111111) (cross:=mixed_000000111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111111) (ps:=profiles) box_000000111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw19,pw54,pw119] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw175 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw175,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (10786081/16777216:ℚ) (4964952387089,4964952387115) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (14980385/16777216:ℚ) (8356505919504,8356505919517) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (14379743/16777216:ℚ) (7831717403172,7831717403188) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw178,pw179,pw180,pw179]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw85.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(52211/2097152:ℚ), (4236687/16777216:ℚ), (-3062711/4194304:ℚ)]

private def mixed_0000010 : ℚ := (125/16384:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw16,pw181] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw182 := cornerPower qLo qHi (3607925/8388608:ℚ) (2625538482747,2625538482774) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7802229/8388608:ℚ) (8914958309646,8914958309656) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (6877835/8388608:ℚ) (7299880827224,7299880827242) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5705077/8388608:ℚ) (5427905530712,5427905530737) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw76,pw165,![pw182,pw183,pw184,pw185]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw174.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(46243/1048576:ℚ), (1224999/4194304:ℚ), (-355201/524288:ℚ)]

private def mixed_0000011 : ℚ := (17425/524288:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw19,pw18,pw54] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw186 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw165,pw0,![pw186,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (2592061/8388608:ℚ) (1554527125122,1554527125145) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (6786365/8388608:ℚ) (7146607724435,7146607724454) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5796547/8388608:ℚ) (5566484006498,5566484006523) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw165,pw165,![pw189,pw190,pw191,pw190]⟩

private def pw192 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw174.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw193 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(191661/1048576:ℚ), (6504459/16777216:ℚ), (-4125481/8388608:ℚ)]

private def mixed_00001 : ℚ := (158949/524288:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw18,pw54,pw193] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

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

private def pw194 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4054017/8388608:ℚ) (3158362480471,3158362480498) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8248321/8388608:ℚ) (9736238096768,9736238096773) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (7349247/8388608:ℚ) (8108650273542,8108650273556) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (5233665/8388608:ℚ) (4734417740547,4734417740574) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw194,pw165,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw200 := cornerPower qLo qHi (3613647/8388608:ℚ) (2632141297208,2632141297235) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (8332239/8388608:ℚ) (9893704659534,9893704659537) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (7265329/8388608:ℚ) (7962390571691,7962390571706) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4793295/8388608:ℚ) (4118753141393,4118753141420) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw194,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15960975/33554432:ℚ) (3079978599917,3079978599945) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (32738191/33554432:ℚ) (9617196455419,9617196455424) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (29127793/33554432:ℚ) (7991278006375,7991278006390) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (21203855/33554432:ℚ) (4831270960558,4831270960584) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw204,pw165,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (14200451/33554432:ℚ) (2559171048120,2559171048146) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (33074819/33554432:ℚ) (9774401086804,9774401086808) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (28791165/33554432:ℚ) (7845394887240,7845394887255) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (19443331/33554432:ℚ) (4211112266336,4211112266363) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw204,pw199,![pw209,pw210,pw211,pw212]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw75.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw213.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100001 : Fin 3 → ℚ := ![(14699/262144:ℚ), (5291969/16777216:ℚ), (-165081/262144:ℚ)]

private def mixed_000100100001 : ℚ := (239/4096:ℚ)

private def form_000100100001 : CornerBilinear := cornerBilinearOf 1 shift_000100100001 mixed_000100100001

private theorem check_000100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100001) (cross:=mixed_000100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100001) (ps:=profiles) box_000100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw19,pw54,pw135] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw214 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw215 := cornerPower qLo qHi (1556799/4194304:ℚ) (2078685440028,2078685440053) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (4178239/4194304:ℚ) (9939360897770,9939360897773) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3555009/4194304:ℚ) (7694302580758,7694302580775) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (2212159/4194304:ℚ) (3627674959576,3627674959603) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw204,pw214,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (3862741/8388608:ℚ) (2925456512881,2925456512908) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (8057045/8388608:ℚ) (9380819741947,9380819741954) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7147307/8388608:ℚ) (7758359120995,7758359121012) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (5435605/8388608:ℚ) (5027203657214,5027203657240) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw43,pw165,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (2987241/8388608:ℚ) (1946577448732,1946577448756) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8230121/8388608:ℚ) (9702210164652,9702210164657) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (6974231/8388608:ℚ) (7462703637869,7462703637887) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4560105/8388608:ℚ) (3805717615383,3805717615410) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw43,pw214,![pw223,pw224,pw225,pw226]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw53.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw227.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001001 : Fin 3 → ℚ := ![(32609/524288:ℚ), (2718263/8388608:ℚ), (-642845/1048576:ℚ)]

private def mixed_0001001001 : ℚ := (4583/65536:ℚ)

private def form_0001001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001001 mixed_0001001001

private theorem check_0001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001001) (cross:=mixed_0001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001001) (ps:=profiles) box_0001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw19,pw29,pw135] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_split box_000100100 false check_0001001000 check_0001001001

private def box_000100101 : RayRectangle := box_00010010.half false true

private def pw228 := cornerPower qLo qHi (10939731/33554432:ℚ) (1692505948433,1692505948456) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (31911251/33554432:ℚ) (9235027860915,9235027860923) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (26809005/33554432:ℚ) (7006723497915,7006723497935) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (19328339/33554432:ℚ) (4171706456195,4171706456223) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw76,pw214,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100101 : Fin 3 → ℚ := ![(17359/262144:ℚ), (171605/524288:ℚ), (-1274445/2097152:ℚ)]

private def mixed_000100101 : ℚ := (10031/131072:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt37 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw19,pw29,pw119] (by decide +kernel) (gx:=gap10Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def box_0001001110 : RayRectangle := box_000100111.half false false

private def box_00010011100 : RayRectangle := box_0001001110.half true false

private theorem check_00010011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011100 :=
  adaptiveCornerCheck_omitted (r:=box_00010011100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010011101 : RayRectangle := box_0001001110.half true true

private theorem check_00010011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011101 :=
  adaptiveCornerCheck_omitted (r:=box_00010011101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001110 :=
  adaptiveCornerCheck_split box_0001001110 true check_00010011100 check_00010011101

private def box_0001001111 : RayRectangle := box_000100111.half false true

private def pw233 := cornerPower qLo qHi (5722031/16777216:ℚ) (1817831231082,1817831231106) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (16207791/16777216:ℚ) (9467423277725,9467423277731) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13676625/16777216:ℚ) (7233507085518,7233507085537) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (9392047/16777216:ℚ) (3987065964322,3987065964350) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw59,pw214,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (8022617/33554432:ℚ) (1035262968191,1035262968210) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (33188441/33554432:ℚ) (9827674440464,9827674440468) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (26580391/33554432:ℚ) (6912258641190,6912258641210) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (15362649/33554432:ℚ) (2898998068529,2898998068556) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw59,pw192,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (3763755/16777216:ℚ) (935843306001,935843306019) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16346667/16777216:ℚ) (9596319415837,9596319415843) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (13013461/16777216:ℚ) (6685528025774,6685528025795) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (7958059/16777216:ℚ) (3066270406465,3066270406493) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw76,pw192,![pw241,pw242,pw243,pw244]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw85.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw245 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw245.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw246 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw247 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001001111 : Fin 3 → ℚ := ![(47629/524288:ℚ), (1510117/4194304:ℚ), (-1093693/2097152:ℚ)]

private def mixed_0001001111 : ℚ := (1153/8192:ℚ)

private def form_0001001111 : CornerBilinear := cornerBilinearOf 1 shift_0001001111 mixed_0001001111

private theorem check_0001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001111) (cross:=mixed_0001001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001111) (ps:=profiles) box_0001001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw246,pw19,pw75,pw247] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_split box_000100111 false check_0001001110 check_0001001111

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

private def pw248 := cornerPower qLo qHi (3635935/33554432:ℚ) (295324276769,295324276779) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (28801759/33554432:ℚ) (7849970837175,7849970837191) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (21529889/33554432:ℚ) (4949540549567,4949540549593) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (20413151/33554432:ℚ) (4548853413613,4548853413640) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw165,pw192,![pw248,pw249,pw250,pw251]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw245.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110 : Fin 3 → ℚ := ![(237305/2097152:ℚ), (3120727/8388608:ℚ), (-2194243/4194304:ℚ)]

private def mixed_000110 : ℚ := (171881/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt50 pt39 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw213,pw19,pw75,pw53] (by decide +kernel) (gx:=gap25Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw252 := cornerPower qLo qHi (3270825/16777216:ℚ) (749164907392,749164907408) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (15853737/16777216:ℚ) (9141733386614,9141733386623) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (12457815/16777216:ℚ) (6238773061464,6238773061487) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8513705/16777216:ℚ) (3412463303210,3412463303238) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw105,pw192,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (103139/1048576:ℚ) (253315770521,253315770530) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1020643/1048576:ℚ) (9581083991897,9581083991903) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (748829/1048576:ℚ) (5864771941402,5864771941426) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (430819/1048576:ℚ) (2441861110118,2441861110145) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw105,pw93,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (347679/2097152:ℚ) (579447001128,579447001142) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1920543/2097152:ℚ) (8698515123527,8698515123539) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1487329/2097152:ℚ) (5800792863804,5800792863828) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1134111/2097152:ℚ) (3774467347416,3774467347443) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw136,pw192,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (1190059/16777216:ℚ) (150882238567,150882238574) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (15870123/16777216:ℚ) (9156713672200,9156713672208) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (11392853/16777216:ℚ) (5414866710820,5414866710846) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (7481515/16777216:ℚ) (2780388960149,2780388960176) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw136,pw93,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw268.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111001 : Fin 3 → ℚ := ![(93351/524288:ℚ), (919481/2097152:ℚ), (-250517/1048576:ℚ)]

private def mixed_000111001 : ℚ := (7307/16384:ℚ)

private def form_000111001 : CornerBilinear := cornerBilinearOf 1 shift_000111001 mixed_000111001

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111001) (cross:=mixed_000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111001) (ps:=profiles) box_000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw19,pw85,pw159] (by decide +kernel) (gx:=gap18Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw270 := cornerPower qLo qHi (83133/4194304:ℚ) (19998104400,19998104404) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (3753149/4194304:ℚ) (8385002838564,8385002838577) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (2538307/4194304:ℚ) (4511227241093,4511227241120) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2180285/4194304:ℚ) (3545179542727,3545179542755) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw165,pw93,![pw270,pw271,pw272,pw273]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw174.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(593973/2097152:ℚ), (8458693/16777216:ℚ), (-26219/2097152:ℚ)]

private def mixed_00011101 : ℚ := (211875/262144:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw274,pw16,pw104,pw145] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def pw275 := cornerPower qLo qHi (469787/16777216:ℚ) (34581216848,34581216852) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16198427/16777216:ℚ) (9458755356337,9458755356343) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (11064549/16777216:ℚ) (5169644568575,5169644568601) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (6761243/16777216:ℚ) (2368240692781,2368240692806) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw136,pw37,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (284609/33554432:ℚ) (5208925896,5208925899) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (31172671/33554432:ℚ) (8898553916885,8898553916895) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (19158977/33554432:ℚ) (4113918362950,4113918362977) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (16492607/33554432:ℚ) (3244154625924,3244154625952) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw165,pw37,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw283.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw283 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw285 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(10655/16384:ℚ), (6304843/8388608:ℚ), (2062387/1048576:ℚ)]

private def mixed_000111110 : ℚ := (490871/131072:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw16,pw119,pw285] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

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

private def pw286 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw287 := cornerPower qLo qHi (511371/4194304:ℚ) (356012325485,356012325496) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4705675/4194304:ℚ) (12000184831371,12000184831389) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (3682933/4194304:ℚ) (8137731763960,8137731763974) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw286,![pw287,pw288,pw289,pw287]⟩

private def pw290 := cornerPower qLo qHi (548979/16777216:ℚ) (44266021679,44266021684) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (19423347/16777216:ℚ) (12612762823228,12612762823251) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (14131085/16777216:ℚ) (7618157403355,7618157403372) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw93,![pw290,pw291,pw292,pw290]⟩

private def pw293 := cornerPower qLo qHi (632601/33554432:ℚ) (18473192007,18473192011) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (34187033/33554432:ℚ) (10300456072993,10300456072998) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (24533223/33554432:ℚ) (6087690613952,6087690613975) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (9021209/33554432:ℚ) (1246816194752,1246816194772) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw76,pw286,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (815623/16777216:ℚ) (82904673007,82904673013) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (18058745/16777216:ℚ) (11237444441555,11237444441567) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (11301383/16777216:ℚ) (5346123347284,5346123347310) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3378681/16777216:ℚ) (788695492660,788695492676) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw76,pw93,![pw297,pw298,pw299,pw300]⟩

private def gap37Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw301 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw302 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0010000 : Fin 3 → ℚ := ![(735937/4194304:ℚ), (1758679/4194304:ℚ), (1010397/1048576:ℚ)]

private def mixed_0010000 : ℚ := (729163/524288:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 1 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw268,pw301,pw54,pw302] (by decide +kernel) (gx:=gap11Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw303 := cornerPower qLo qHi (1058827/33554432:ℚ) (41791729270,41791729275) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (40884213/33554432:ℚ) (13677253521768,13677253521800) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (26224651/33554432:ℚ) (6766207895924,6766207895945) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw192,![pw303,pw304,pw305,pw303]⟩

private def pw306 := cornerPower qLo qHi (2383027/16777216:ℚ) (453523875651,453523875663) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (18588493/16777216:ℚ) (11764387584136,11764387584152) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (10771635/16777216:ℚ) (4954417064853,4954417064879) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (1811277/16777216:ℚ) (293603507510,293603507520) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw76,pw192,![pw306,pw307,pw308,pw309]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw268.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw268 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw310 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw311 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_0010001 : Fin 3 → ℚ := ![(2443123/4194304:ℚ), (13027235/16777216:ℚ), (-3971725/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-978023/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw310,pw311,pw75,pw269] (by decide +kernel) (gx:=gap11Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw312 := cornerPower qLo qHi (3674369/16777216:ℚ) (900862242664,900862242681) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (21491455/16777216:ℚ) (14806631050826,14806631050868) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (12062977/16777216:ℚ) (5928293810191,5928293810215) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw165,![pw312,pw313,pw314,pw312]⟩

private def pw315 := cornerPower qLo qHi (11614839/33554432:ℚ) (1861013878405,1861013878429) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (38716809/33554432:ℚ) (12545988569175,12545988569197) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (20003447/33554432:ℚ) (4405001057754,4405001057782) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (3226231/33554432:ℚ) (244346917445,244346917454) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw76,pw165,![pw315,pw316,pw317,pw318]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw245.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw319 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(1045951/4194304:ℚ), (1176861/2097152:ℚ), (-4331103/4194304:ℚ)]

private def mixed_001001 : ℚ := (-279437/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw319,pw53,pw245] (by decide +kernel) (gx:=gap11Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def pw320 := cornerPower qLo qHi (21470379/33554432:ℚ) (4927874453654,4927874453680) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (45638485/33554432:ℚ) (16282511560178,16282511560235) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw320,pw321,pw320,pw320]⟩

private def pw322 := cornerPower qLo qHi (26180125/33554432:ℚ) (6748008686556,6748008686576) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (40928739/33554432:ℚ) (13700869950433,13700869950465) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (17791517/33554432:ℚ) (3658342205554,3658342205581) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw322,pw323,pw324,pw324]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw174.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw325 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(46481/524288:ℚ), (8260295/16777216:ℚ), (-7507613/8388608:ℚ)]

private def mixed_00110 : ℚ := (-443645/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw325,pw85,pw135] (by decide +kernel) (gx:=gap11Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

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

private def pw326 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw192,pw0,![pw326,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (5924935/33554432:ℚ) (640351088055,640351088070) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (22702151/33554432:ℚ) (5383429034567,5383429034592) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (19240889/33554432:ℚ) (4141830448483,4141830448511) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31090759/33554432:ℚ) (8861521853145,8861521853155) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw192,pw165,![pw329,pw330,pw331,pw332]⟩

private def shift_01000 : Fin 3 → ℚ := ![(-36281/262144:ℚ), (3810179/16777216:ℚ), (-6060055/8388608:ℚ)]

private def mixed_01000 : ℚ := (-331491/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw53,pw74,pw325] (by decide +kernel) (gx:=gap33Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw333 := cornerPower qLo qHi (161511/33554432:ℚ) (2122138215,2122138218) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (25327335/33554432:ℚ) (6402953559425,6402953559447) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16615705/33554432:ℚ) (3282616309814,3282616309842) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw192,pw192,![pw333,pw334,pw335,pw334]⟩

private def pw336 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_010010 : Fin 3 → ℚ := ![(1688765/4194304:ℚ), (2167441/4194304:ℚ), (-600235/4194304:ℚ)]

private def mixed_010010 : ℚ := (968885/1048576:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt51 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw336,pw29,pw104,pw18] (by decide +kernel) (gx:=gap33Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw337 := cornerPower qLo qHi (1620709/33554432:ℚ) (82057497273,82057497278) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (31933723/33554432:ℚ) (9245337525349,9245337525357) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (18397925/33554432:ℚ) (3857934290355,3857934290383) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (15156507/33554432:ℚ) (2837585635205,2837585635232) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw165,pw286,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (2827473/16777216:ℚ) (594722724466,594722724480) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (13949743/16777216:ℚ) (7463789937565,7463789937583) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (7021777/16777216:ℚ) (2514500330321,2514500330348) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (9755439/16777216:ℚ) (4234323170303,4234323170331) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw192,pw286,![pw341,pw342,pw343,pw344]⟩

private def gap41Cap : ℚ := 4*(pw93.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw93 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010011 : Fin 3 → ℚ := ![(160067/4194304:ℚ), (7088033/16777216:ℚ), (-1090983/2097152:ℚ)]

private def mixed_010011 : ℚ := (-559813/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt72 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw274,pw16,pw135,pw74] (by decide +kernel) (gx:=gap33Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw345 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw286,pw0,![pw345,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (10155395/33554432:ℚ) (1504251128437,1504251128459) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (23399037/33554432:ℚ) (5647693210467,5647693210491) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw286,pw286,![pw348,pw349,pw348,pw349]⟩

private def gap42Cap : ℚ := 4*(pw165.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw165 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw350 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(-306145/4194304:ℚ), (6621821/16777216:ℚ), (-4660233/8388608:ℚ)]

private def mixed_0101 : ℚ := (-400629/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw75,pw135,pw350] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

private def pw351 := cornerPower qLo qHi (3558379/33554432:ℚ) (285402455840,285402455850) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (29996053/33554432:ℚ) (8372108836134,8372108836147) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16141291/33554432:ℚ) (3135310038681,3135310038709) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (17413141/33554432:ℚ) (3535797091606,3535797091634) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw214,pw286,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (2597743/8388608:ℚ) (1559931576058,1559931576080) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (7888017/8388608:ℚ) (9070819671321,9070819671330) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3646319/8388608:ℚ) (2669959744283,2669959744310) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2645137/8388608:ℚ) (1605279480716,1605279480738) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw214,pw192,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (3173561/8388608:ℚ) (2142491443128,2142491443153) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (7312199/8388608:ℚ) (8043958622646,8043958622660) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3117895/8388608:ℚ) (2083234124499,2083234124524) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw192,pw192,![pw359,pw360,pw359,pw361]⟩

private def gap43Cap : ℚ := 4*(pw93.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw93 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw362 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0110001 : Fin 3 → ℚ := ![(585/2097152:ℚ), (433071/1048576:ℚ), (-814601/1048576:ℚ)]

private def mixed_0110001 : ℚ := (-206705/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt73 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw362,pw16,pw174,pw247] (by decide +kernel) (gx:=gap32Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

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

private def pw363 := cornerPower qLo qHi (20011599/33554432:ℚ) (4407846672478,4407846672505) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (30320049/33554432:ℚ) (8515888414751,8515888414763) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (11622991/33554432:ℚ) (1863084538027,1863084538051) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (5154225/33554432:ℚ) (513447303149,513447303162) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw192,pw165,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (7860569/33554432:ℚ) (1002315906483,1002315906501) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (25693863/33554432:ℚ) (6550438511323,6550438511345) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (12054873/33554432:ℚ) (1973994221080,1973994221105) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (21499559/33554432:ℚ) (4938493775198,4938493775224) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw93,pw286,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (22481285/33554432:ℚ) (5300653762302,5300653762327) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (27850363/33554432:ℚ) (7442971730881,7442971730898) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (9898373/33554432:ℚ) (1444358330585,1444358330607) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (6878843/33554432:ℚ) (811286286500,811286286516) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw93,pw165,![pw371,pw372,pw373,pw374]⟩

private def gap44Cap : ℚ := 4*(pw192.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw192 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-108471/2097152:ℚ), (419439/1048576:ℚ), (-6496171/8388608:ℚ)]

private def mixed_011100 : ℚ := (-264063/1048576:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 1 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw54,pw213,pw135] (by decide +kernel) (gx:=gap34Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half false true

private def pw375 := cornerPower qLo qHi (12503831/16777216:ℚ) (6275337075336,6275337075359) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (12661993/16777216:ℚ) (6401611696359,6401611696381) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (4115223/16777216:ℚ) (1078090824517,1078090824536) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (4273385/16777216:ℚ) (1144497613065,1144497613085) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw286,pw165,![pw375,pw376,pw377,pw378]⟩

private def gap45Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-98837/1048576:ℚ), (6621821/16777216:ℚ), (-6463659/8388608:ℚ)]

private def mixed_011101 : ℚ := (-231551/1048576:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt81 pt75 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw75,pw227,pw104] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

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

private def pw379 := cornerPower qLo qHi (40338893/33554432:ℚ) (13389239950015,13389239950044) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (26769971/33554432:ℚ) (6990560894728,6990560894748) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (6784461/33554432:ℚ) (793714447051,793714447067) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw286,pw0,![pw379,pw380,pw381,pw381]⟩

private def pw382 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw165,pw0,![pw382,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (12950705/8388608:ℚ) (19903501768853,19903501768948) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (3826511/8388608:ℚ) (2882086375556,2882086375583) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (367793/8388608:ℚ) (70385616403,70385616408) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw165,pw0,![pw385,pw386,pw387,pw387]⟩

private def gap46Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw388 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw389 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(-1417163/8388608:ℚ), (4578913/16777216:ℚ), (-5681687/8388608:ℚ)]

private def mixed_10 : ℚ := (-414539/2097152:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw53,pw285,pw389] (by decide +kernel) (gx:=gap44Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half false true

private def pw390 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw391 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw390,pw390,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw392,pw393,pw393,pw393]⟩

private def pw394 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw395 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-503951/2097152:ℚ), (2588777/8388608:ℚ), (-10437795/16777216:ℚ)]

private def mixed_11 : ℚ := (-2583735/8388608:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw232,pw302,pw395] (by decide +kernel) (gx:=gap40Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10010101Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100111Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)]⟩,
  ⟨![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)],![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)],![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (32167987/33554432:ℚ) (9353065292171,9353065292179) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34940877/33554432:ℚ) (10662764996330,10662764996338) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (24466795/33554432:ℚ) (6061585599829,6061585599852) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32855403/33554432:ℚ) (9671827460822,9671827460827) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34253461/33554432:ℚ) (10332196436093,10332196436098) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (30157487/33554432:ℚ) (8443635393968,8443635393981) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32757073/33554432:ℚ) (9625989394086,9625989394091) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (34351791/33554432:ℚ) (10379246212911,10379246212917) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5614713/8388608:ℚ) (5292272916166,5292272916192) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7711865/8388608:ℚ) (8751863916028,8751863916039) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (8016775/8388608:ℚ) (9306615310337,9306615310344) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (6663289/8388608:ℚ) (6942274280686,6942274280706) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(6055/131072:ℚ), (2138259/16777216:ℚ), (-108951/131072:ℚ)]

private def mixed_0000000 : ℚ := (2557/524288:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def pw23 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw24 := cornerPower qLo qHi (20646753/33554432:ℚ) (4631635495356,4631635495383) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (33229665/33554432:ℚ) (9847029332447,9847029332451) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (33879199/33554432:ℚ) (10153839213926,10153839213930) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower qLo qHi (23462777/33554432:ℚ) (5672096586500,5672096586524) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31851385/33554432:ℚ) (9207583369412,9207583369420) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33160327/33554432:ℚ) (9814482827111,9814482827115) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (25559929/33554432:ℚ) (6496401952295,6496401952317) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (4911175/8388608:ℚ) (4280446773805,4280446773833) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8056903/8388608:ℚ) (9380557700434,9380557700441) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (8196025/8388608:ℚ) (9638580442741,9638580442747) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (5435463/8388608:ℚ) (5026995504246,5026995504273) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw27,pw23,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_000000100 : Fin 3 → ℚ := ![(14087/262144:ℚ), (2448111/16777216:ℚ), (-845725/1048576:ℚ)]

private def mixed_000000100 : ℚ := (1965/131072:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half true false

private def pw40 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw41 := cornerPower qLo qHi (4686609/8388608:ℚ) (3974404480280,3974404480308) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8356625/8388608:ℚ) (9939638021520,9939638021523) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8420591/8388608:ℚ) (10060496752416,10060496752420) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw41,pw42,pw43,pw41]⟩

private def pw44 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (20145695/33554432:ℚ) (4454752743161,4454752743188) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (32728607/33554432:ℚ) (9612734528863,9612734528868) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33331681/33554432:ℚ) (9894986792643,9894986792647) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (21194271/33554432:ℚ) (4827810332334,4827810332361) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw44,pw23,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (2280765/4194304:ℚ) (3807602719161,3807602719188) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4115773/4194304:ℚ) (9704872852803,9704872852808) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4141763/4194304:ℚ) (9802184401751,9802184401756) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2411837/4194304:ℚ) (4160203440613,4160203440641) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw44,pw40,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw54.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00000010100 : Fin 3 → ℚ := ![(15325/262144:ℚ), (2624383/16777216:ℚ), (-827997/1048576:ℚ)]

private def mixed_00000010100 : ℚ := (371/16384:ℚ)

private def form_00000010100 : CornerBilinear := cornerBilinearOf 1 shift_00000010100 mixed_00000010100

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010100) (cross:=mixed_00000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010100) (ps:=profiles) box_00000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw22,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00000010101 : RayRectangle := box_0000001010.half true true

private def box_000000101010 : RayRectangle := box_00000010101.half false false

private theorem check_000000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101010 :=
  adaptiveCornerCheck_omitted (r:=box_000000101010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(3755416155714,3755416155741),
    (7257576926331,7257576926376),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101011 : RayRectangle := box_00000010101.half false true

private def pw56 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (9248133/16777216:ℚ) (3890669681122,3890669681149) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16588165/16777216:ℚ) (9821990931528,9821990931533) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16704123/16777216:ℚ) (9931036261460,9931036261464) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9510277/16777216:ℚ) (4066908284891,4066908284919) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw56,pw40,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw62 := cornerPower qLo qHi (8302021/16777216:ℚ) (3278965060920,3278965060947) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (16690629/16777216:ℚ) (9918323849745,9918323849749) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (16601659/16777216:ℚ) (9834657651959,9834657651963) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (8564165/16777216:ℚ) (3444575293021,3444575293049) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw56,pw61,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (8177195/16777216:ℚ) (3201168765919,3201168765947) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (16565803/16777216:ℚ) (9801013152069,9801013152073) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16464341/16777216:ℚ) (9706039849190,9706039849195) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8701483/16777216:ℚ) (3532523010818,3532523010845) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw44,pw61,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw71.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000000101011 : Fin 3 → ℚ := ![(4111/65536:ℚ), (1382183/8388608:ℚ), (-406263/524288:ℚ)]

private def mixed_000000101011 : ℚ := (247/8192:ℚ)

private def form_000000101011 : CornerBilinear := cornerBilinearOf 1 shift_000000101011 mixed_000000101011

private theorem check_000000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101011) (cross:=mixed_000000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101011) (ps:=profiles) box_000000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw20,pw20,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_split box_00000010101 false check_000000101010 check_000000101011

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 true check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def pw73 := cornerPower qLo qHi (3963799/8388608:ℚ) (3047688951819,3047688951846) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (8158103/8388608:ℚ) (9567992336262,9567992336268) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8094825/8388608:ℚ) (9450633460738,9450633460745) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (4488087/8388608:ℚ) (3710896161827,3710896161855) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw27,pw61,![pw73,pw74,pw75,pw76]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw71.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011 : Fin 3 → ℚ := ![(16149/262144:ℚ), (339337/2097152:ℚ), (-819161/1048576:ℚ)]

private def mixed_0000001011 : ℚ := (1801/65536:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw20,pw55] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw77 := cornerPower qLo qHi (14857287/33554432:ℚ) (2749310667506,2749310667533) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31634503/33554432:ℚ) (9108410418652,9108410418661) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (31280057/33554432:ℚ) (8947188951311,8947188951321) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (19051591/33554432:ℚ) (4077431467797,4077431467824) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw61,![pw77,pw78,pw79,pw80]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw71.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(62699/1048576:ℚ), (2629095/16777216:ℚ), (-3323037/4194304:ℚ)]

private def mixed_00000011 : ℚ := (47/2048:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt13 pt3 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw20,pw20,pw82] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw83 := cornerPower qLo qHi (14055125/16777216:ℚ) (7553354489194,7553354489212) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (15305003/16777216:ℚ) (8645327104229,8645327104240) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (18249429/16777216:ℚ) (11426091688697,11426091688711) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (3215933/8388608:ℚ) (2188006988160,2188006988186) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (7410237/8388608:ℚ) (8215564379672,8215564379686) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7269827/8388608:ℚ) (7970205144837,7970205144852) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (5313085/8388608:ℚ) (4848792135454,4848792135481) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw86,pw87,pw88,pw89]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw71.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(157279/2097152:ℚ), (344399/2097152:ℚ), (-3267909/4194304:ℚ)]

private def mixed_000001 : ℚ := (26841/524288:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw19,pw20,pw92] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw93 := cornerPower qLo qHi (23554147/33554432:ℚ) (5707146014397,5707146014422) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (26777501/33554432:ℚ) (6993677729764,6993677729784) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (40331363/33554432:ℚ) (13385278791664,13385278791693) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw93,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (8472495/33554432:ℚ) (1128773436801,1128773436820) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (25249711/33554432:ℚ) (6371878195522,6371878195545) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (25081937/33554432:ℚ) (6304903756016,6304903756038) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw96,pw97,pw98,pw97]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(-32067/4194304:ℚ), (1715317/16777216:ℚ), (-397707/524288:ℚ)]

private def mixed_00001 : ℚ := (82433/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw91,pw37,pw100] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private def box_00010000000 : RayRectangle := box_0001000000.half true false

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000001 : RayRectangle := box_0001000000.half true true

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_omitted (r:=box_00010000001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def box_00010000010 : RayRectangle := box_0001000001.half true false

private def pw101 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw102 := cornerPower qLo qHi (7235849/16777216:ℚ) (2637081249903,2637081249930) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16673033/16777216:ℚ) (9901756060084,9901756060088) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (16357111/16777216:ℚ) (9606038883413,9606038883418) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (7760137/16777216:ℚ) (2946283288141,2946283288169) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw44,pw101,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (13973857/33554432:ℚ) (2494749905200,2494749905226) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32848225/33554432:ℚ) (9668478605121,9668478605126) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32163487/33554432:ℚ) (9350991602251,9350991602258) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16071009/33554432:ℚ) (3113700198147,3113700198175) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw27,pw101,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw110.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000010 : Fin 3 → ℚ := ![(17959/262144:ℚ), (366325/2097152:ℚ), (-792173/1048576:ℚ)]

private def mixed_00010000010 : ℚ := (1353/32768:ℚ)

private def form_00010000010 : CornerBilinear := cornerBilinearOf 1 shift_00010000010 mixed_00010000010

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000010) (cross:=mixed_00010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000010) (ps:=profiles) box_00010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt13 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw20,pw20,pw54] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_00010000011 : RayRectangle := box_0001000001.half true true

private def box_000100000110 : RayRectangle := box_00010000011.half false false

private theorem check_000100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000110 :=
  adaptiveCornerCheck_omitted (r:=box_000100000110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2774259099357,2774259099384),
    (6543997301413,6543997301466),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000111 : RayRectangle := box_00010000011.half false true

private def pw111 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (7111375/16777216:ℚ) (2565543417333,2565543417360) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16548559/16777216:ℚ) (9784847872391,9784847872395) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (16219441/16777216:ℚ) (9478211357955,9478211357962) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (7897807/16777216:ℚ) (3029556553731,3029556553758) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw111,pw101,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw117 := cornerPower qLo qHi (6175763/16777216:ℚ) (2051539463023,2051539463048) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (16661523/16777216:ℚ) (9890924170548,9890924170551) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16106477/16777216:ℚ) (9373796303059,9373796303066) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6962195/16777216:ℚ) (2480767072114,2480767072140) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (6051771/16777216:ℚ) (1986640620439,1986640620463) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (16537531/16777216:ℚ) (9774514906881,9774514906886) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15968325/16777216:ℚ) (9246680681711,9246680681719) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7100347/16777216:ℚ) (2559240458530,2559240458557) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw27,pw116,![pw121,pw122,pw123,pw124]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw125.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000111 : Fin 3 → ℚ := ![(9807/131072:ℚ), (776767/4194304:ℚ), (-767199/1048576:ℚ)]

private def mixed_000100000111 : ℚ := (909/16384:ℚ)

private def form_000100000111 : CornerBilinear := cornerBilinearOf 1 shift_000100000111 mixed_000100000111

private theorem check_000100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000111) (cross:=mixed_000100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000111) (ps:=profiles) box_000100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw20,pw19,pw71] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_split box_00010000011 false check_000100000110 check_000100000111

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 true check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5904169184603,5904169184663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2254005459782,2254005459808),
    (6165745954114,6165745954171),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def box_000100010 : RayRectangle := box_00010001.half true false

private def pw126 := cornerPower qLo qHi (5556251/16777216:ℚ) (1735066820057,1735066820081) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16042011/16777216:ℚ) (9314400510436,9314400510444) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15415269/16777216:ℚ) (8744255712242,8744255712253) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7653403/16777216:ℚ) (2882313793287,2882313793314) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw116,![pw126,pw127,pw128,pw129]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw125.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100010 : Fin 3 → ℚ := ![(78143/1048576:ℚ), (3069301/16777216:ℚ), (-1551467/2097152:ℚ)]

private def mixed_000100010 : ℚ := (6869/131072:ℚ)

private def form_000100010 : CornerBilinear := cornerBilinearOf 1 shift_000100010 mixed_000100010

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100010) (cross:=mixed_000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100010) (ps:=profiles) box_000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt23 pt14 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw20,pw19,pw72] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_000100011 : RayRectangle := box_00010001.half true true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private def box_00010001100 : RayRectangle := box_0001000110.half true false

private def pw130 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw131 := cornerPower qLo qHi (2561623/8388608:ℚ) (1525694009141,1525694009163) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (8328791/8388608:ℚ) (9887216359837,9887216359841) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (7924137/8388608:ℚ) (9136741056224,9136741056232) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3085911/8388608:ℚ) (2049464866683,2049464866708) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw130,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (2901959/8388608:ℚ) (1859235750753,1859235750777) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8144839/8388608:ℚ) (9543347920833,9543347920839) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (7845945/8388608:ℚ) (8994257839375,8994257839385) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (3688391/8388608:ℚ) (2718951503079,2718951503106) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw135,pw116,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (9753359/33554432:ℚ) (1410964108614,1410964108636) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (32822031/33554432:ℚ) (9656261572483,9656261572488) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31141105/33554432:ℚ) (8884276313911,8884276313921) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (12899087/33554432:ℚ) (2197545934258,2197545934284) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw135,pw130,![pw140,pw141,pw142,pw143]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw91.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw144.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010001100 : Fin 3 → ℚ := ![(11005/131072:ℚ), (1665209/8388608:ℚ), (-182821/262144:ℚ)]

private def mixed_00010001100 : ℚ := (2573/32768:ℚ)

private def form_00010001100 : CornerBilinear := cornerBilinearOf 1 shift_00010001100 mixed_00010001100

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001100) (cross:=mixed_00010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001100) (ps:=profiles) box_00010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw20,pw19,pw145] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00010001101 : RayRectangle := box_0001000110.half true true

private def box_000100011010 : RayRectangle := box_00010001101.half false false

private theorem check_000100011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011010 :=
  adaptiveCornerCheck_omitted (r:=box_000100011010) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1907352913248,1907352913272),
    (5770253977045,5770253977105),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011011 : RayRectangle := box_00010001101.half false true

private def pw146 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4999929/16777216:ℚ) (1467899635208,1467899635230) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16534265/16777216:ℚ) (9771455518404,9771455518408) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15709447/16777216:ℚ) (9010213010057,9010213010066) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6310649/16777216:ℚ) (2123010875435,2123010875460) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw146,pw130,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (2040245/8388608:ℚ) (1063704541847,1063704541866) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8331701/8388608:ℚ) (9892692170592,9892692170596) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7790155/8388608:ℚ) (8893102136068,8893102136078) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2695605/8388608:ℚ) (1654093891787,1654093891810) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw90,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (7916301/33554432:ℚ) (1013602764153,1013602764172) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33082125/33554432:ℚ) (9777823397195,9777823397200) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30881011/33554432:ℚ) (8766955809108,8766955809119) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (11062029/33554432:ℚ) (1722592847698,1722592847721) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw135,pw90,![pw155,pw156,pw157,pw158]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw91.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw159.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000100011011 : Fin 3 → ℚ := ![(24745/262144:ℚ), (3576143/16777216:ℚ), (-341461/524288:ℚ)]

private def mixed_000100011011 : ℚ := (455/4096:ℚ)

private def form_000100011011 : CornerBilinear := cornerBilinearOf 1 shift_000100011011 mixed_000100011011

private theorem check_000100011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011011) (cross:=mixed_000100011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011011) (ps:=profiles) box_000100011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw20,pw37,pw160] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_split box_00010001101 false check_000100011010 check_000100011011

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 true check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def pw161 := cornerPower qLo qHi (928451/4194304:ℚ) (916234426743,916234426761) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (4074179/4194304:ℚ) (9549883910928,9549883910934) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3790141/4194304:ℚ) (8516368750621,8516368750633) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1452739/4194304:ℚ) (1862810416398,1862810416422) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw7,pw90,![pw161,pw162,pw163,pw164]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw159.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000111 : Fin 3 → ℚ := ![(48877/524288:ℚ), (440441/2097152:ℚ), (-700897/1048576:ℚ)]

private def mixed_0001000111 : ℚ := (6641/65536:ℚ)

private def form_0001000111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111 mixed_0001000111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111) (cross:=mixed_0001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111) (ps:=profiles) box_0001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt30 pt24 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw20,pw37,pw145] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 true check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw165 := cornerPower qLo qHi (2741919/16777216:ℚ) (566454509590,566454509604) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15324831/16777216:ℚ) (8663085773256,8663085773268) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14035297/16777216:ℚ) (7536472493338,7536472493356) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6936223/16777216:ℚ) (2466115310740,2466115310766) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw90,![pw165,pw166,pw167,pw168]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw159.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001 : Fin 3 → ℚ := ![(203167/2097152:ℚ), (1758625/8388608:ℚ), (-90215/131072:ℚ)]

private def mixed_0001001 : ℚ := (49785/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt31 pt16 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw20,pw37,pw55] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half false false

private def box_00010100100 : RayRectangle := box_0001010010.half true false

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_omitted (r:=box_00010100100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100101 : RayRectangle := box_0001010010.half true true

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_omitted (r:=box_00010100101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 true check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half false true

private def box_00010100110 : RayRectangle := box_0001010011.half true false

private theorem check_00010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100110 :=
  adaptiveCornerCheck_omitted (r:=box_00010100110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100111 : RayRectangle := box_0001010011.half true true

private theorem check_00010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100111 :=
  adaptiveCornerCheck_omitted (r:=box_00010100111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_split box_0001010011 true check_00010100110 check_00010100111

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 false check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw169 := cornerPower qLo qHi (3845465/33554432:ℚ) (322749552592,322749552602) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (33205593/33554432:ℚ) (9835725690334,9835725690338) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (29708967/33554432:ℚ) (8245465388813,8245465388827) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (8039769/33554432:ℚ) (1038773232222,1038773232241) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (1987077/33554432:ℚ) (113345099348,113345099354) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (31347205/33554432:ℚ) (8977649916252,8977649916261) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (27373051/33554432:ℚ) (7241808230990,7241808231009) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (10375685/33554432:ℚ) (1556295745130,1556295745153) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw177.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101 : Fin 3 → ℚ := ![(162073/1048576:ℚ), (578687/2097152:ℚ), (-887317/2097152:ℚ)]

private def mixed_00010101 : ℚ := (42691/131072:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw20,pw91,pw110] (by decide +kernel) (gx:=gap12Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half false true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def box_0001011100 : RayRectangle := box_000101110.half false false

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011101 : RayRectangle := box_000101110.half false true

private def pw178 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw179 := cornerPower qLo qHi (1453605/16777216:ℚ) (207174527179,207174527188) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16133669/16777216:ℚ) (9398891432707,9398891432714) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (14275035/16777216:ℚ) (7741523354426,7741523354442) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4599333/16777216:ℚ) (1285912401481,1285912401502) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw178,pw17,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (619149/16777216:ℚ) (53563389601,53563389606) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16347789/16777216:ℚ) (9597363405134,9597363405140) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (14060915/16777216:ℚ) (7558286852192,7558286852209) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3764877/16777216:ℚ) (936285519000,936285519017) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw178,pw15,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (408497/33554432:ℚ) (9236184030,9236184034) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (31865777/33554432:ℚ) (9214178370445,9214178370453) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (26854479/33554432:ℚ) (7025570044745,7025570044764) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (8797105/33554432:ℚ) (1198082621471,1198082621491) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw187,pw188,pw189,pw190]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw191.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_0001011101 : Fin 3 → ℚ := ![(309107/1048576:ℚ), (6733505/16777216:ℚ), (138495/262144:ℚ)]

private def mixed_0001011101 : ℚ := (22583/16384:ℚ)

private def form_0001011101 : CornerBilinear := cornerBilinearOf 1 shift_0001011101 mixed_0001011101

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011101) (cross:=mixed_0001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011101) (ps:=profiles) box_0001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw20,pw16,pw144] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 false check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half true true

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_omitted (r:=box_000101111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw193 := cornerPower qLo qHi (1703209/33554432:ℚ) (88775812157,88775812163) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (26869033/33554432:ℚ) (7031605847369,7031605847389) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (23462615/33554432:ℚ) (5672034514272,5672034514296) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (18480425/33554432:ℚ) (3885389691497,3885389691524) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw61,pw90,![pw193,pw194,pw195,pw196]⟩

private def shift_000110 : Fin 3 → ℚ := ![(1024283/4194304:ℚ), (5371097/16777216:ℚ), (-676883/2097152:ℚ)]

private def mixed_000110 : ℚ := (38163/65536:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt32 pt18 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw37,pw16,pw39] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw197 := cornerPower qLo qHi (3566659/33554432:ℚ) (286455751285,286455751295) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (28732483/33554432:ℚ) (7820065748646,7820065748662) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (25793469/33554432:ℚ) (6590732229297,6590732229319) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16149571/33554432:ℚ) (3137859548586,3137859548614) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw23,pw90,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (70151/8388608:ℚ) (5093227749,5093227753) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (7410183/8388608:ℚ) (8215469490396,8215469490410) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (6221305/8388608:ℚ) (6226708608373,6226708608396) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3215879/8388608:ℚ) (2187948757417,2187948757443) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011100 : Fin 3 → ℚ := ![(601385/2097152:ℚ), (3146465/8388608:ℚ), (-135373/2097152:ℚ)]

private def mixed_00011100 : ℚ := (105353/131072:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw37,pw99,pw71] (by decide +kernel) (gx:=gap3Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private def pw206 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw207 := cornerPower qLo qHi (833013/33554432:ℚ) (28574568547,28574568551) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (32721419/33554432:ℚ) (9609388585476,9609388585482) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (25998837/33554432:ℚ) (6674097420877,6674097420899) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (7555595/33554432:ℚ) (941383419152,941383419170) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw206,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (665807/8388608:ℚ) (180301739066,180301739074) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7722801/8388608:ℚ) (8771542719396,8771542719406) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (5908687/8388608:ℚ) (5738130569694,5738130569718) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2479921/8388608:ℚ) (1449290151142,1449290151164) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw23,pw206,![pw211,pw212,pw213,pw214]⟩

private def gap28Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011101 : Fin 3 → ℚ := ![(266937/2097152:ℚ), (4962913/16777216:ℚ), (-732695/1048576:ℚ)]

private def mixed_00011101 : ℚ := (-61871/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw20,pw99,pw160] (by decide +kernel) (gx:=gap3Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw215 := cornerPower qLo qHi (4632351/33554432:ℚ) (433524835306,433524835318) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (28922081/33554432:ℚ) (7902011531876,7902011531891) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (21409567/33554432:ℚ) (4905770592883,4905770592910) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (12144865/33554432:ℚ) (1997401577933,1997401577957) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw61,pw206,![pw215,pw216,pw217,pw218]⟩

private def gap29Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0001111 : Fin 3 → ℚ := ![(128029/2097152:ℚ), (4268373/16777216:ℚ), (-640987/1048576:ℚ)]

private def mixed_0001111 : ℚ := (-105673/524288:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt38 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw37,pw39,pw54] (by decide +kernel) (gx:=gap9Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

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

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw220 := cornerPower qLo qHi (42165/33554432:ℚ) (252548203,252548206) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (35609419/33554432:ℚ) (10987927898561,10987927898571) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (31499445/33554432:ℚ) (9046853351674,9046853351683) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw220,pw221,pw222,pw220]⟩

private def pw223 := cornerPower qLo qHi (184009/4194304:ℚ) (70453875362,70453875368) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (4534583/4194304:ℚ) (11316040401446,11316040401458) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (3854025/4194304:ℚ) (8745002846421,8745002846432) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw223,pw224,pw225,pw223]⟩

private def pw226 := cornerPower qLo qHi (791307/16777216:ℚ) (79021549264,79021549270) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (17034485/16777216:ℚ) (10244132687609,10244132687614) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (14422795/16777216:ℚ) (7868913569569,7868913569584) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1305845/16777216:ℚ) (174802958845,174802958853) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (1635227/16777216:ℚ) (249676742928,249676742937) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (17239141/16777216:ℚ) (10439886644659,10439886644665) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (14218139/16777216:ℚ) (7692675766606,7692675766623) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (461925/16777216:ℚ) (33668459470,33668459475) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw230,pw231,pw232,pw233]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw191.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000001 : Fin 3 → ℚ := ![(203659/524288:ℚ), (3952415/8388608:ℚ), (-2444795/1048576:ℚ)]

private def mixed_001000001 : ℚ := (-257933/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 1 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw92,pw19,pw192] (by decide +kernel) (gx:=gap0Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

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

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw234 := cornerPower qLo qHi (2445325/16777216:ℚ) (472458667306,472458667318) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (18526195/16777216:ℚ) (11701957758381,11701957758396) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (15028237/16777216:ℚ) (8398853267544,8398853267556) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw90,![pw234,pw235,pw236,pw234]⟩

private def pw237 := cornerPower qLo qHi (3414355/16777216:ℚ) (801934948520,801934948536) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (17557165/16777216:ℚ) (10746781870597,10746781870606) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (13900115/16777216:ℚ) (7421747623925,7421747623943) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1317203/16777216:ℚ) (177218865236,177218865244) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw90,![pw237,pw238,pw239,pw240]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw177.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw241 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw242 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_00100010 : Fin 3 → ℚ := ![(27403/131072:ℚ), (2727045/8388608:ℚ), (-1219425/1048576:ℚ)]

private def mixed_00100010 : ℚ := (-69839/131072:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw242,pw37,pw219] (by decide +kernel) (gx:=gap0Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def pw243 := cornerPower qLo qHi (6097655/16777216:ℚ) (2010567060912,2010567060936) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (19068169/16777216:ℚ) (12249169190616,12249169190635) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (14486263/16777216:ℚ) (7923867330406,7923867330422) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw243,pw244,pw245,pw243]⟩

private def pw246 := cornerPower qLo qHi (14242833/33554432:ℚ) (2571287526180,2571287526207) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (36088815/33554432:ℚ) (11223306976533,11223306976544) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (26825745/33554432:ℚ) (7013659161672,7013659161692) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (10048529/33554432:ℚ) (1479239533993,1479239534015) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw61,![pw246,pw247,pw248,pw249]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw159.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw250 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(268555/2097152:ℚ), (2281225/8388608:ℚ), (-996515/1048576:ℚ)]

private def mixed_0010010 : ℚ := (-109463/524288:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw250,pw91,pw125] (by decide +kernel) (gx:=gap0Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw251 := cornerPower qLo qHi (9915515/33554432:ℚ) (1448324867384,1448324867405) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (32027525/33554432:ℚ) (9288417665966,9288417665974) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (22498427/33554432:ℚ) (5307061218150,5307061218175) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2667397/33554432:ℚ) (180749288700,180749288708) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw23,pw90,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (6020103/16777216:ℚ) (1970188920911,1970188920936) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (14951417/16777216:ℚ) (8330908658887,8330908658900) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (10214407/16777216:ℚ) (4554386701631,4554386701659) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2368505/16777216:ℚ) (449151261044,449151261057) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw61,pw90,![pw255,pw256,pw257,pw258]⟩

private def gap33Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(128029/2097152:ℚ), (4268373/16777216:ℚ), (-3835823/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-9723/32768:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt52 pt43 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw19,pw81,pw125] (by decide +kernel) (gx:=gap9Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw259 := cornerPower qLo qHi (6848439/8388608:ℚ) (7250492116712,7250492116730) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (9928777/8388608:ℚ) (13062567181417,13062567181444) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw259,pw260,pw259,pw259]⟩

private def pw261 := cornerPower qLo qHi (923189/1048576:ℚ) (8172159718642,8172159718656) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1173963/1048576:ℚ) (11960505547431,11960505547448) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (792117/1048576:ℚ) (6411133194098,6411133194120) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw261,pw262,pw263,pw263]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw71.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw264 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(75199/1048576:ℚ), (262895/1048576:ℚ), (-3807995/4194304:ℚ)]

private def mixed_001100 : ℚ := (-100769/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw264,pw16,pw99] (by decide +kernel) (gx:=gap0Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_omitted (r:=box_001101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (4444444444440,4444444444509),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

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

private def pw265 := cornerPower qLo qHi (19541943/33554432:ℚ) (4245013711468,4245013711496) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (22401097/33554432:ℚ) (5270718494828,5270718494854) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (44707767/33554432:ℚ) (15759367011643,15759367011694) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw90,pw0,![pw265,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (4389321/16777216:ℚ) (1194099702196,1194099702216) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (12387895/16777216:ℚ) (6183366186115,6183366186138) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (8583625/16777216:ℚ) (3456988983894,3456988983922) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (8193591/16777216:ℚ) (3211348013201,3211348013228) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw90,pw206,![pw268,pw269,pw270,pw271]⟩

private def gap35Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw272 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(48013/4194304:ℚ), (3852283/16777216:ℚ), (-729841/1048576:ℚ)]

private def mixed_0100 : ℚ := (-134087/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt43 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw16,pw82,pw272] (by decide +kernel) (gx:=gap24Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw273 := cornerPower qLo qHi (485685/1048576:ℚ) (2952798804680,2952798804707) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (562891/1048576:ℚ) (3730626681620,3730626681648) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (1534261/1048576:ℚ) (18280717747449,18280717747526) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw206,pw0,![pw273,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (13428073/33554432:ℚ) (2342087094092,2342087094117) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (20126359/33554432:ℚ) (4447977809808,4447977809835) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw206,pw206,![pw276,pw277,pw276,pw277]⟩

private def pw278 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw279 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-455127/4194304:ℚ), (3349143/16777216:ℚ), (-12192777/16777216:ℚ)]

private def mixed_0101 : ℚ := (-10147/65536:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw18,pw278,pw279] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw280 := cornerPower qLo qHi (9835197/16777216:ℚ) (4289323656636,4289323656663) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (15330627/16777216:ℚ) (8668279419020,8668279419032) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1446589/16777216:ℚ) (205591878264,205591878272) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw280,pw281,pw280,pw282]⟩

private def pw283 := cornerPower qLo qHi (6012971/8388608:ℚ) (5899472332673,5899472332697) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (6569941/8388608:ℚ) (6788759396871,6788759396891) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3915819/8388608:ℚ) (2989425612438,2989425612466) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (278485/8388608:ℚ) (45291617471,45291617476) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw90,pw61,![pw283,pw284,pw285,pw286]⟩

private def gap36Cap : ℚ := 4*(pw90.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw90 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(48013/4194304:ℚ), (3852283/16777216:ℚ), (-7119833/8388608:ℚ)]

private def mixed_01100 : ℚ := (-235199/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw37,pw55,pw71] (by decide +kernel) (gx:=gap24Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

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

private def pw287 := cornerPower qLo qHi (9902641/8388608:ℚ) (13008109860252,13008109860278) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (6874575/8388608:ℚ) (7294397547599,7294397547618) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (3611185/8388608:ℚ) (2629299559731,2629299559758) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw90,pw0,![pw287,pw288,pw289,pw289]⟩

private def pw290 := cornerPower qLo qHi (11071759/8388608:ℚ) (15524954543953,15524954544002) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (5705457/8388608:ℚ) (5428478566596,5428478566621) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (2683151/8388608:ℚ) (1641997826454,1641997826477) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw206,pw0,![pw290,pw291,pw292,pw292]⟩

private def gap37Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw293 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(-455127/4194304:ℚ), (3349143/16777216:ℚ), (-14081747/16777216:ℚ)]

private def mixed_0111 : ℚ := (-27041/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw272,pw99,pw293,pw38] (by decide +kernel) (gx:=gap29Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw294 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw295 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw294,pw294,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (65921627/33554432:ℚ) (29163166237074,29163166237286) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1187237/33554432:ℚ) (50105183436,50105183441) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw296,pw297,pw297,pw297]⟩

private def gap38Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw298 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw299 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-912021/8388608:ℚ), (1202329/8388608:ℚ), (-6568631/8388608:ℚ)]

private def mixed_1 : ℚ := (-3033333/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw298,pw278,pw54,pw299] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)], ![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10100111Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)], ![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10010101Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100111Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

