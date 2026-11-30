-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:29:58.765263+00:00
-- url     : https://prove2.me/submissions/a368d027-f03e-4732-99b8-0fc23ed74c84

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

namespace HlawkaExplicitHighZeroBox10000Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (29146001/33554432:ℚ) (7999196987085,7999196987100) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (37962863/33554432:ℚ) (12160973984414,12160973984433) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (14826079/33554432:ℚ) (2740163170847,2740163170874) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (31603295/33554432:ℚ) (9094172675343,9094172675352) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (35505569/33554432:ℚ) (10937181450171,10937181450180) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (10655781/16777216:ℚ) (4870225115326,4870225115352) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14510043/16777216:ℚ) (7944493571493,7944493571508) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (19044389/16777216:ℚ) (12224966145211,12224966145230) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (3638539/16777216:ℚ) (886978731261,886978731278) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12027147/16777216:ℚ) (5900409274936,5900409274960) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13138677/16777216:ℚ) (6787772678211,6787772678232) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(1125045/8388608:ℚ), (2756247/16777216:ℚ), (-2680219/4194304:ℚ)]

private def mixed_0000 : ℚ := (142719/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw17] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def pw18 := cornerPower qLo qHi (1994841/8388608:ℚ) (1026430461726,1026430461745) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (8286297/8388608:ℚ) (9807382035020,9807382035024) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (8490919/8388608:ℚ) (10193997126200,10193997126205) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw22 := cornerPower qLo qHi (13027667/33554432:ℚ) (2232366354599,2232366354624) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (29804883/33554432:ℚ) (8287697947303,8287697947317) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33109677/33554432:ℚ) (9790733410097,9790733410102) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17221971/33554432:ℚ) (3474470327238,3474470327265) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (6240623/33554432:ℚ) (695264591946,695264591961) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (31406447/33554432:ℚ) (9004556122858,9004556122867) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31508113/33554432:ℚ) (9050799446291,9050799446300) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10434927/33554432:ℚ) (1570403182860,1570403182883) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw34 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000 : Fin 3 → ℚ := ![(209041/1048576:ℚ), (4477305/16777216:ℚ), (-2175043/4194304:ℚ)]

private def mixed_0001000 : ℚ := (59671/524288:ℚ)

private def form_0001000 : CornerBilinear := cornerBilinearOf 1 shift_0001000 mixed_0001000

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000) (cross:=mixed_0001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000) (ps:=profiles) box_0001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw37 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw38 := cornerPower qLo qHi (175531/524288:ℚ) (1765226004521,1765226004545) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (437675/524288:ℚ) (7511213900376,7511213900393) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (479829/524288:ℚ) (8689708620790,8689708620801) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (306603/524288:ℚ) (4272814232715,4272814232743) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1131843/8388608:ℚ) (418056748838,418056748850) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7423299/8388608:ℚ) (8238528920533,8238528920547) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (7256765/8388608:ℚ) (7947519780928,7947519780943) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3228995/8388608:ℚ) (2202109150548,2202109150574) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw46.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(464333/2097152:ℚ), (2400531/8388608:ℚ), (-507429/1048576:ℚ)]

private def mixed_0001001 : ℚ := (5027/32768:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw48,pw34,pw49] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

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

private def pw50 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw51 := cornerPower qLo qHi (7107459/33554432:ℚ) (854434868652,854434868669) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32273283/33554432:ℚ) (9401636214012,9401636214018) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (32738429/33554432:ℚ) (9617307268411,9617307268416) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (9204611/33554432:ℚ) (1287229867625,1287229867646) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw50,pw13,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (970641/8388608:ℚ) (327698582519,327698582529) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (8310673/8388608:ℚ) (9853148501681,9853148501685) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (7942255/8388608:ℚ) (9169873908854,9169873908862) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1494929/8388608:ℚ) (649760334956,649760334971) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw31,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (1530091/16777216:ℚ) (224716427749,224716427757) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (16210155/16777216:ℚ) (9469612011584,9469612011591) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15247125/16777216:ℚ) (8593566463356,8593566463368) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (3627243/16777216:ℚ) (882618242717,882618242734) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw21,pw31,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101001 : Fin 3 → ℚ := ![(33831/131072:ℚ), (5765965/16777216:ℚ), (-460933/2097152:ℚ)]

private def mixed_000101001 : ℚ := (22227/65536:ℚ)

private def form_000101001 : CornerBilinear := cornerBilinearOf 1 shift_000101001 mixed_000101001

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001) (cross:=mixed_000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001) (ps:=profiles) box_000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw34,pw34,pw66] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw67 := cornerPower qLo qHi (1481611/33554432:ℚ) (71178844081,71178844086) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (30841739/33554432:ℚ) (8749291456644,8749291456654) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (27878517/33554432:ℚ) (7454900701752,7454900701770) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (9870219/33554432:ℚ) (1437852411642,1437852411664) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw37,pw31,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00010101 : Fin 3 → ℚ := ![(653261/2097152:ℚ), (818715/2097152:ℚ), (-140529/2097152:ℚ)]

private def mixed_00010101 : ℚ := (16835/32768:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw16,pw16,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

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

private theorem check_00010110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110010 :=
  adaptiveCornerCheck_omitted (r:=box_00010110010) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110011 : RayRectangle := box_0001011001.half false true

private def pw72 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (3469393/33554432:ℚ) (274173307615,274173307625) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (32829521/33554432:ℚ) (9659754369635,9659754369641) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31133615/33554432:ℚ) (8880889757655,8880889757666) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (6615121/33554432:ℚ) (762544631372,762544631388) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw72,pw31,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (1970321/33554432:ℚ) (111833962850,111833962856) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (33427601/33554432:ℚ) (9940156929271,9940156929274) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (30535535/33554432:ℚ) (8612014012228,8612014012240) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (5116049/33554432:ℚ) (507432809064,507432809078) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw72,pw30,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (99215/2097152:ℚ) (79403813662,79403813668) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2065295/2097152:ℚ) (9760306637431,9760306637436) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1866865/2097152:ℚ) (8316344219025,8316344219038) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (361359/2097152:ℚ) (615996649816,615996649831) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw86.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110011 : Fin 3 → ℚ := ![(167737/524288:ℚ), (3454243/8388608:ℚ), (156537/524288:ℚ)]

private def mixed_00010110011 : ℚ := (13165/16384:ℚ)

private def form_00010110011 : CornerBilinear := cornerBilinearOf 1 shift_00010110011 mixed_00010110011

private theorem check_00010110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110011) (cross:=mixed_00010110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110011) (ps:=profiles) box_00010110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw34,pw48,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_split box_0001011001 false check_00010110010 check_00010110011

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_omitted (r:=box_000101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw87 := cornerPower qLo qHi (220221/33554432:ℚ) (3468960591,3468960595) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (31677501/33554432:ℚ) (9128040468704,9128040468712) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (27042755/33554432:ℚ) (7103799007937,7103799007956) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (8608829/33554432:ℚ) (1157697100480,1157697100499) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw37,pw30,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_000101110 : Fin 3 → ℚ := ![(941285/2097152:ℚ), (8800845/16777216:ℚ), (527649/524288:ℚ)]

private def mixed_000101110 : ℚ := (26419/16384:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw34,pw48,pw66] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private def pw92 := cornerPower qLo qHi (909507/33554432:ℚ) (32843751980,32843751984) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (33415363/33554432:ℚ) (9934389650251,9934389650254) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (29499197/33554432:ℚ) (8153379879182,8153379879196) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (5103811/33554432:ℚ) (505510296297,505510296310) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw21,pw63,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw97 := cornerPower qLo qHi (107205/4194304:ℚ) (29925030860,29925030864) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4039365/4194304:ℚ) (9420868129216,9420868129223) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (3562811/4194304:ℚ) (7721083907684,7721083907701) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (893637/4194304:ℚ) (862381918042,862381918059) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw96,pw30,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (264647/33554432:ℚ) (4641864315,4641864318) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32770503/33554432:ℚ) (9632245259058,9632245259064) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (28046905/33554432:ℚ) (7526394478033,7526394478051) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (6556103/33554432:ℚ) (751790017848,751790017864) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw96,pw63,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw105.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw106.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010111100 : Fin 3 → ℚ := ![(30541/65536:ℚ), (4584955/8388608:ℚ), (1035515/524288:ℚ)]

private def mixed_00010111100 : ℚ := (21235/8192:ℚ)

private def form_00010111100 : CornerBilinear := cornerBilinearOf 1 shift_00010111100 mixed_00010111100

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111100) (cross:=mixed_00010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111100) (ps:=profiles) box_00010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw34,pw107,pw65] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00010111101 : RayRectangle := box_0001011110.half true true

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_omitted (r:=box_00010111101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 true check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def box_00010111110 : RayRectangle := box_0001011111.half true false

private def pw108 := cornerPower qLo qHi (3961/1048576:ℚ) (1445308861,1445308864) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1011847/1048576:ℚ) (9450542789873,9450542789880) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (823161/1048576:ℚ) (6813911132144,6813911132165) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (258183/1048576:ℚ) (1084619170195,1084619170214) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw37,pw63,![pw108,pw109,pw110,pw111]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw46.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00010111110 : Fin 3 → ℚ := ![(903197/1048576:ℚ), (14558943/16777216:ℚ), (3129555/524288:ℚ)]

private def mixed_00010111110 : ℚ := (61505/8192:ℚ)

private def form_00010111110 : CornerBilinear := cornerBilinearOf 1 shift_00010111110 mixed_00010111110

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111110) (cross:=mixed_00010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111110) (ps:=profiles) box_00010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw34,pw15,pw112] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00010111111 : RayRectangle := box_0001011111.half true true

private def box_000101111110 : RayRectangle := box_00010111111.half true false

private def pw113 := cornerPower qLo qHi (42539/33554432:ℚ) (256107848,256107851) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (33072683/33554432:ℚ) (9773400615316,9773400615320) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (27744725/33554432:ℚ) (7398275351471,7398275351489) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (6333995/33554432:ℚ) (711824208999,711824209014) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw96,pw85,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (383237/33554432:ℚ) (8347475160,8347475163) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (32646907/33554432:ℚ) (9574729316443,9574729316449) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (26073349/33554432:ℚ) (6704439656789,6704439656810) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (8005371/33554432:ℚ) (1031737889891,1031737889910) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw37,pw85,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw122 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw122.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000101111110 : Fin 3 → ℚ := ![(588423/1048576:ℚ), (5307829/8388608:ℚ), (-406865/262144:ℚ)]

private def mixed_000101111110 : ℚ := (-34377/16384:ℚ)

private def form_000101111110 : CornerBilinear := cornerBilinearOf 1 shift_000101111110 mixed_000101111110

private theorem check_000101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111110) (cross:=mixed_000101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111110) (ps:=profiles) box_000101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw34,pw123,pw32] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_000101111111 : RayRectangle := box_00010111111.half true true

private def pw124 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw125 := cornerPower qLo qHi (85907/33554432:ℚ) (780223210,780223213) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (33468525/33554432:ℚ) (9959451741361,9959451741365) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (27348883/33554432:ℚ) (7231676787205,7231676787224) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6205549/33554432:ℚ) (689081418831,689081418847) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw96,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (341103/16777216:ℚ) (20821211076,20821211080) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16436113/16777216:ℚ) (9679677814235,9679677814240) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (12924015/16777216:ℚ) (6612842484529,6612842484550) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (3853201/16777216:ℚ) (971337735831,971337735849) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw37,pw124,![pw129,pw130,pw131,pw132]⟩

private def gap12Cap : ℚ := 4*(pw121.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw121 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111111 : Fin 3 → ℚ := ![(452277/1048576:ℚ), (4469711/8388608:ℚ), (-2083101/262144:ℚ)]

private def mixed_000101111111 : ℚ := (-170523/16384:ℚ)

private def form_000101111111 : CornerBilinear := cornerBilinearOf 1 shift_000101111111 mixed_000101111111

private theorem check_000101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111111) (cross:=mixed_000101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111111) (ps:=profiles) box_000101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw34,pw123,pw32] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_split box_00010111111 true check_000101111110 check_000101111111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 true check_00010111110 check_00010111111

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

private def pw133 := cornerPower qLo qHi (1002997/33554432:ℚ) (38353368000,38353368005) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (26168821/33554432:ℚ) (6743391257780,6743391257801) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (24162827/33554432:ℚ) (5942660831656,5942660831680) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (17780213/33554432:ℚ) (3654658865904,3654658865931) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw133,pw134,pw135,pw136]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(275615/1048576:ℚ), (1330611/4194304:ℚ), (-1214715/4194304:ℚ)]

private def mixed_000110 : ℚ := (432531/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw107,pw48,pw138] (by decide +kernel) (gx:=gap13Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw139 := cornerPower qLo qHi (601281/16777216:ℚ) (51134143088,51134143093) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (14078783/16777216:ℚ) (7573515666096,7573515666113) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (11087041/16777216:ℚ) (5186310596212,5186310596238) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (7787327/16777216:ℚ) (2962661931771,2962661931798) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0001110 : Fin 3 → ℚ := ![(2350333/4194304:ℚ), (9681153/16777216:ℚ), (1571997/2097152:ℚ)]

private def mixed_0001110 : ℚ := (420101/262144:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw48,pw15,pw36] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def pw144 := cornerPower qLo qHi (3984747/33554432:ℚ) (341472956073,341472956084) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (29569685/33554432:ℚ) (8184280341464,8184280341478) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (20761963/33554432:ℚ) (4672665300234,4672665300260) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (12792469/33554432:ℚ) (2168826484149,2168826484175) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw124,![pw144,pw145,pw146,pw147]⟩

private def gap14Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111 : Fin 3 → ℚ := ![(891763/4194304:ℚ), (6187387/16777216:ℚ), (-1921769/2097152:ℚ)]

private def mixed_0001111 : ℚ := (-4831/4096:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw34,pw123,pw33] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half true false

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001 : RayRectangle := box_001000000.half true true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 true check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half true false

private def box_00100001000 : RayRectangle := box_0010000100.half false false

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_omitted (r:=box_00100001000) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001001 : RayRectangle := box_0010000100.half false true

private def box_001000010010 : RayRectangle := box_00100001001.half true false

private def box_0010000100100 : RayRectangle := box_001000010010.half false false

private theorem check_0010000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(751335153259,751335153276),
    (4110497302741,4110497302810),
    (3569670374969,3569670375039)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000100101 : RayRectangle := box_001000010010.half false true

private def box_00100001001010 : RayRectangle := box_0010000100101.half true false

private def pw148 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw149 := cornerPower qLo qHi (355113/33554432:ℚ) (7397611379,7397611382) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (33199319/33554432:ℚ) (9832780355512,9832780355516) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (26569513/33554432:ℚ) (6907775579957,6907775579977) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (6984919/33554432:ℚ) (831204257469,831204257486) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw148,pw124,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (498493/33554432:ℚ) (12663232788,12663232792) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33318083/33554432:ℚ) (9888589441281,9888589441285) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (26450749/33554432:ℚ) (6858900224912,6858900224932) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (6841539/33554432:ℚ) (804324139004,804324139021) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw148,pw121,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (841577/33554432:ℚ) (29041577966,29041577971) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (32974999/33554432:ℚ) (9727687248718,9727687248723) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (25745257/33554432:ℚ) (6571217591286,6571217591308) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (7547031/33554432:ℚ) (939692785529,939692785547) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw37,pw121,![pw157,pw158,pw159,pw160]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw46.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := 4*(pw161.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw161 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001001010 : Fin 3 → ℚ := ![(197195/524288:ℚ), (4122389/8388608:ℚ), (-412083/131072:ℚ)]

private def mixed_00100001001010 : ℚ := (-15991/4096:ℚ)

private def form_00100001001010 : CornerBilinear := cornerBilinearOf 1 shift_00100001001010 mixed_00100001001010

private theorem check_00100001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001001010) (cross:=mixed_00100001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001001010) (ps:=profiles) box_00100001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt24 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw34,pw105,pw32] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_00100001001011 : RayRectangle := box_0010000100101.half true true

private def pw162 := cornerPower qLo qHi (324953/16777216:ℚ) (19280521227,19280521230) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16714407/16777216:ℚ) (9940728634853,9940728634856) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (13170009/16777216:ℚ) (6813446201387,6813446201407) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3345063/16777216:ℚ) (776293668867,776293668883) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw148,pw85,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (62871/2097152:ℚ) (38531644602,38531644606) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2067049/2097152:ℚ) (9773447921403,9773447921407) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1602967/2097152:ℚ) (6531703056765,6531703056787) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (461417/2097152:ℚ) (907464393589,907464393607) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw37,pw85,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw170.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001001011 : Fin 3 → ℚ := ![(97075/262144:ℚ), (4088343/8388608:ℚ), (-343991/131072:ℚ)]

private def mixed_00100001001011 : ℚ := (-6473/2048:ℚ)

private def form_00100001001011 : CornerBilinear := cornerBilinearOf 1 shift_00100001001011 mixed_00100001001011

private theorem check_00100001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001001011) (cross:=mixed_00100001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001001011) (ps:=profiles) box_00100001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw34,pw105,pw32] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0010000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100101 :=
  adaptiveCornerCheck_split box_0010000100101 true check_00100001001010 check_00100001001011

private theorem check_001000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010 :=
  adaptiveCornerCheck_split box_001000010010 false check_0010000100100 check_0010000100101

private def box_001000010011 : RayRectangle := box_00100001001.half true true

private theorem check_001000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011 :=
  adaptiveCornerCheck_omitted (r:=box_001000010011) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(751335153259,751335153276),
    (4279782806063,4279782806133),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_split box_00100001001 true check_001000010010 check_001000010011

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 false check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half true true

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(446386514298,446386514310),
    (4110497302741,4110497302810),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 true check_0010000100 check_0010000101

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

private def pw171 := cornerPower qLo qHi (328557/8388608:ℚ) (58861628134,58861628139) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9108627/8388608:ℚ) (11394179109281,11394179109294) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7668589/8388608:ℚ) (8674150983684,8674150983695) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw171,pw172,pw173,pw171]⟩

private def pw174 := cornerPower qLo qHi (4288565/33554432:ℚ) (383649326520,383649326531) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (37654475/33554432:ℚ) (12004770178965,12004770178983) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (29454389/33554432:ℚ) (8133759427166,8133759427181) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw174,pw175,pw176,pw174]⟩

private def pw177 := cornerPower qLo qHi (2860763/33554432:ℚ) (201952995194,201952995202) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (34887973/33554432:ℚ) (10637187906490,10637187906498) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (28026587/33554432:ℚ) (7517754553621,7517754553639) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1333541/33554432:ℚ) (60238486194,60238486199) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw21,pw31,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (6030391/33554432:ℚ) (658509351826,658509351841) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (35912649/33554432:ℚ) (11136597136631,11136597136642) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (27001911/33554432:ℚ) (7086801116189,7086801116209) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1836087/33554432:ℚ) (100001047864,100001047870) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw181,pw182,pw183,pw184]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw64.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_00100010 : Fin 3 → ℚ := ![(186477/524288:ℚ), (7627373/16777216:ℚ), (-2439513/2097152:ℚ)]

private def mixed_00100010 : ℚ := (-195291/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw185,pw48,pw143] (by decide +kernel) (gx:=gap1Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw186 := cornerPower qLo qHi (10909021/33554432:ℚ) (1684981658800,1684981658823) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (39422627/33554432:ℚ) (12910424167552,12910424167577) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (27686237/33554432:ℚ) (7373571316473,7373571316491) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw186,pw187,pw188,pw186]⟩

private def pw189 := cornerPower qLo qHi (7845827/33554432:ℚ) (999338160237,999338160255) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (34097213/33554432:ℚ) (10257595980235,10257595980240) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (24623043/33554432:ℚ) (6123054059760,6123054059783) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (542781/33554432:ℚ) (14492177246,14492177250) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (3693075/8388608:ℚ) (2724426219615,2724426219642) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (8889837/8388608:ℚ) (10963449810714,10963449810724) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5790227/8388608:ℚ) (5556867681399,5556867681423) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1595923/8388608:ℚ) (720696557989,720696558004) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw193,pw194,pw195,pw196]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw46.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(943059/4194304:ℚ), (6104127/16777216:ℚ), (-912555/1048576:ℚ)]

private def mixed_001001 : ℚ := (-306017/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw197,pw107,pw137] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

private def box_001010000 : RayRectangle := box_00101000.half true false

private def box_0010100000 : RayRectangle := box_001010000.half false false

private def box_00101000000 : RayRectangle := box_0010100000.half true false

private def pw198 := cornerPower qLo qHi (1346693/33554432:ℚ) (61182824760,61182824765) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (33256315/33554432:ℚ) (9859549130450,9859549130454) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (25463941/33554432:ℚ) (6457776671870,6457776671892) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7041915/33554432:ℚ) (841979916627,841979916644) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw37,pw63,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower qLo qHi (177947/4194304:ℚ) (66810731535,66810731540) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4016357/4194304:ℚ) (9335959663117,9335959663124) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3061531/4194304:ℚ) (6071583279836,6071583279859) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1132773/4194304:ℚ) (1255803962625,1255803962646) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw202,pw124,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (2148483/33554432:ℚ) (128280391723,128280391730) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (32454525/33554432:ℚ) (9485456731713,9485456731719) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (24168579/33554432:ℚ) (5944903170833,5944903170857) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8337277/33554432:ℚ) (1100354197534,1100354197553) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw202,pw63,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw211.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw211 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw85.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw85 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00101000000 : Fin 3 → ℚ := ![(153603/524288:ℚ), (3599285/8388608:ℚ), (-865239/524288:ℚ)]

private def mixed_00101000000 : ℚ := (-15105/8192:ℚ)

private def form_00101000000 : CornerBilinear := cornerBilinearOf 1 shift_00101000000 mixed_00101000000

private theorem check_00101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000000) (cross:=mixed_00101000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000000) (ps:=profiles) box_00101000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw34,pw212,pw112] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00101000001 : RayRectangle := box_0010100000.half true true

private def box_001010000010 : RayRectangle := box_00101000001.half false false

private theorem check_001010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000010 :=
  adaptiveCornerCheck_omitted (r:=box_001010000010) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010000011 : RayRectangle := box_00101000001.half false true

private def pw213 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw214 := cornerPower qLo qHi (870261/16777216:ℚ) (91878023842,91878023848) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (16431243/16777216:ℚ) (9675132414351,9675132414356) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (12404597/16777216:ℚ) (6196584806032,6196584806055) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3848331/16777216:ℚ) (969392662634,969392662652) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw213,pw63,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (2479375/33554432:ℚ) (160976049064,160976049071) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (33172209/33554432:ℚ) (9820057285329,9820057285333) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (24499471/33554432:ℚ) (6074421508433,6074421508456) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (6957809/33554432:ℚ) (826096840155,826096840172) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw213,pw30,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (2905349/33554432:ℚ) (206964370116,206964370124) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (32746235/33554432:ℚ) (9620942009493,9620942009498) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (23876869/33554432:ℚ) (5831578219249,5831578219273) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (7580411/33554432:ℚ) (946288717848,946288717866) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw202,pw30,![pw222,pw223,pw224,pw225]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw211.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw211 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw106.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001010000011 : Fin 3 → ℚ := ![(33585/131072:ℚ), (6806743/16777216:ℚ), (-4913/4096:ℚ)]

private def mixed_001010000011 : ℚ := (-18013/16384:ℚ)

private def form_001010000011 : CornerBilinear := cornerBilinearOf 1 shift_001010000011 mixed_001010000011

private theorem check_001010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000011) (cross:=mixed_001010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000011) (ps:=profiles) box_001010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw34,pw46,pw32] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000001 :=
  adaptiveCornerCheck_split box_00101000001 false check_001010000010 check_001010000011

private theorem check_0010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000 :=
  adaptiveCornerCheck_split box_0010100000 true check_00101000000 check_00101000001

private def box_0010100001 : RayRectangle := box_001010000.half false true

private def pw226 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw227 := cornerPower qLo qHi (1117383/16777216:ℚ) (136541084529,136541084536) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15659833/16777216:ℚ) (8965152524606,8965152524616) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (11603143/16777216:ℚ) (5574133514858,5574133514883) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (5174073/16777216:ℚ) (1549753826895,1549753826918) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw226,pw124,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (3783441/33554432:ℚ) (314537772497,314537772507) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (31868143/33554432:ℚ) (9215262734881,9215262734889) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (22657809/33554432:ℚ) (5366772754549,5366772754574) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (8799471/33554432:ℚ) (1198593379127,1198593379147) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw226,pw30,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw235.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100001 : Fin 3 → ℚ := ![(118693/524288:ℚ), (3215275/8388608:ℚ), (-1169119/1048576:ℚ)]

private def mixed_0010100001 : ℚ := (-33451/32768:ℚ)

private def form_0010100001 : CornerBilinear := cornerBilinearOf 1 shift_0010100001 mixed_0010100001

private theorem check_0010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100001) (cross:=mixed_0010100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100001) (ps:=profiles) box_0010100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw34,pw46,pw66] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_split box_001010000 false check_0010100000 check_0010100001

private def box_001010001 : RayRectangle := box_00101000.half true true

private def box_0010100010 : RayRectangle := box_001010001.half false false

private theorem check_0010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100010 :=
  adaptiveCornerCheck_omitted (r:=box_0010100010) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100011 : RayRectangle := box_001010001.half false true

private def pw236 := cornerPower qLo qHi (560355/4194304:ℚ) (411558036424,411558036436) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4158237/4194304:ℚ) (9864051585168,9864051585172) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2919651/4194304:ℚ) (5631699751514,5631699751539) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (750365/4194304:ℚ) (653761135029,653761135044) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw202,pw31,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (5402367/33554432:ℚ) (553174227295,553174227308) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (32346369/33554432:ℚ) (9435403872914,9435403872921) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (22179583/33554432:ℚ) (5188350008442,5188350008468) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7180545/33554432:ℚ) (868402416134,868402416152) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw226,pw31,![pw240,pw241,pw242,pw243]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw86.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100011 : Fin 3 → ℚ := ![(211919/1048576:ℚ), (6246131/16777216:ℚ), (-246175/262144:ℚ)]

private def mixed_0010100011 : ℚ := (-41435/65536:ℚ)

private def form_0010100011 : CornerBilinear := cornerBilinearOf 1 shift_0010100011 mixed_0010100011

private theorem check_0010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100011) (cross:=mixed_0010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100011) (ps:=profiles) box_0010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw34,pw138,pw112] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_split box_001010001 false check_0010100010 check_0010100011

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 true check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half false true

private def pw244 := cornerPower qLo qHi (3652481/16777216:ℚ) (892371557573,892371557590) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (15221887/16777216:ℚ) (8571031904978,8571031904990) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (9943937/16777216:ℚ) (4364731074331,4364731074358) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (4736127/16777216:ℚ) (1347055707504,1347055707526) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw244,pw245,pw246,pw247]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101001 : Fin 3 → ℚ := ![(347171/2097152:ℚ), (5792545/16777216:ℚ), (-1833519/2097152:ℚ)]

private def mixed_00101001 : ℚ := (-76307/131072:ℚ)

private def form_00101001 : CornerBilinear := cornerBilinearOf 1 shift_00101001 mixed_00101001

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101001) (cross:=mixed_00101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101001) (ps:=profiles) box_00101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt27 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw16,pw138,pw47] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half true true

private def box_00101010 : RayRectangle := box_0010101.half false false

private theorem check_00101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_omitted (r:=box_00101010) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101011 : RayRectangle := box_0010101.half false true

private def pw248 := cornerPower qLo qHi (8767049/33554432:ℚ) (1191601311981,1191601312001) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (33175991/33554432:ℚ) (9821831861420,9821831861424) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (21349961/33554432:ℚ) (4884140698512,4884140698538) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3815863/33554432:ℚ) (318820599238,318820599248) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw226,pw13,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (10758611/33554432:ℚ) (1648308624883,1648308624906) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (31184429/33554432:ℚ) (8903874335131,8903874335141) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (19147219/33554432:ℚ) (4109917461702,4109917461729) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (6018605/33554432:ℚ) (656470650961,656470650976) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw252,pw253,pw254,pw255]⟩

private def shift_00101011 : Fin 3 → ℚ := ![(70881/524288:ℚ), (5671391/16777216:ℚ), (-1712365/2097152:ℚ)]

private def mixed_00101011 : ℚ := (-88967/262144:ℚ)

private def form_00101011 : CornerBilinear := cornerBilinearOf 1 shift_00101011 mixed_00101011

private theorem check_00101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101011) (cross:=mixed_00101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101011) (ps:=profiles) box_00101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw34,pw211,pw66] (by decide +kernel) (gx:=gap28Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 false check_00101010 check_00101011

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

private def pw256 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw256,pw257,pw256,pw256]⟩

private def pw258 := cornerPower qLo qHi (14673851/16777216:ℚ) (8087113768125,8087113768140) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (18880581/16777216:ℚ) (12058724639480,12058724639499) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10479547/16777216:ℚ) (4743178917070,4743178917096) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw258,pw259,pw260,pw260]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(742777/4194304:ℚ), (6225737/16777216:ℚ), (-3711025/4194304:ℚ)]

private def mixed_00110 : ℚ := (-51469/262144:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt53 pt39 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw261,pw123,pw46] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw262 := cornerPower qLo qHi (8836117/16777216:ℚ) (3619543642729,3619543642757) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (12135403/16777216:ℚ) (5984807030623,5984807030646) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (21419029/16777216:ℚ) (14727622253596,14727622253638) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw262,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (8101807/33554432:ℚ) (1051506268390,1051506268409) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (25452625/33554432:ℚ) (6453228751233,6453228751255) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (16490415/33554432:ℚ) (3243471257522,3243471257550) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (17064017/33554432:ℚ) (3424098545870,3424098545898) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw124,![pw265,pw266,pw267,pw268]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0100 : Fin 3 → ℚ := ![(19311/1048576:ℚ), (4558349/16777216:ℚ), (-9474557/16777216:ℚ)]

private def mixed_0100 : ℚ := (-119433/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt27 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw107,pw15,pw261] (by decide +kernel) (gx:=gap2Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw270 := cornerPower qLo qHi (14045743/33554432:ℚ) (2515121570048,2515121570075) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (19508689/33554432:ℚ) (4233570234951,4233570234978) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (47600175/33554432:ℚ) (17405651270570,17405651270637) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw124,pw0,![pw270,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (12245421/33554432:ℚ) (2023676952881,2023676952905) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (21309011/33554432:ℚ) (4869301166327,4869301166354) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw124,pw124,![pw273,pw274,pw273,pw274]⟩

private def gap32Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw275 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0101 : Fin 3 → ℚ := ![(25345/2097152:ℚ), (4531795/16777216:ℚ), (-2378487/4194304:ℚ)]

private def mixed_0101 : ℚ := (-517123/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw212,pw46,pw275] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw276 := cornerPower qLo qHi (14908305/33554432:ℚ) (2764288965969,2764288965996) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (27034735/33554432:ℚ) (7100460169401,7100460169420) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (10257519/33554432:ℚ) (1528297195492,1528297195514) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw276,pw277,pw276,pw278]⟩

private def gap33Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(19311/1048576:ℚ), (4558349/16777216:ℚ), (-661207/1048576:ℚ)]

private def mixed_011000 : ℚ := (-16317/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt52 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw48,pw235,pw36] (by decide +kernel) (gx:=gap2Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw279 := cornerPower qLo qHi (8944983/16777216:ℚ) (3690479064234,3690479064262) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16220841/16777216:ℚ) (9479508084789,9479508084795) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (556375/16777216:ℚ) (45214954394,45214954399) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw279,pw280,pw279,pw281]⟩

private def pw282 := cornerPower qLo qHi (22235497/33554432:ℚ) (5209096059116,5209096059142) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (28096151/33554432:ℚ) (7547350792518,7547350792535) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (13846889/33554432:ℚ) (2458918251695,2458918251721) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (2930327/33554432:ℚ) (209791614276,209791614284) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw282,pw283,pw284,pw285]⟩

private def shift_011001 : Fin 3 → ℚ := ![(240447/4194304:ℚ), (2621123/8388608:ℚ), (-3328725/4194304:ℚ)]

private def mixed_011001 : ℚ := (-195837/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 1 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw211,pw16,pw49,pw66] (by decide +kernel) (gx:=gap2Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw286 := cornerPower qLo qHi (26770923/33554432:ℚ) (6990954920456,6990954920476) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (23560725/33554432:ℚ) (5709672401726,5709672401751) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (9993707/33554432:ℚ) (1466468801702,1466468801724) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (6783509/33554432:ℚ) (793537929843,793537929859) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw124,pw3,![pw286,pw287,pw288,pw289]⟩

private def gap34Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(25345/2097152:ℚ), (4531795/16777216:ℚ), (-3068447/4194304:ℚ)]

private def mixed_01110 : ℚ := (-97953/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw123,pw14,pw269] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw290 := cornerPower qLo qHi (37250803/33554432:ℚ) (11801431986927,11801431986943) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (29858061/33554432:ℚ) (8311146929899,8311146929912) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (12084979/33554432:ℚ) (1981813600556,1981813600581) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw290,pw291,pw292,pw292]⟩

private def pw293 := cornerPower qLo qHi (42045993/33554432:ℚ) (14298361089298,14298361089335) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (25062871/33554432:ℚ) (6297309252425,6297309252448) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (8491561/33554432:ℚ) (1132802088316,1132802088335) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw124,pw0,![pw293,pw294,pw295,pw295]⟩

private def pw296 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw297 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01111 : Fin 3 → ℚ := ![(-40679/2097152:ℚ), (5281363/16777216:ℚ), (-3443231/4194304:ℚ)]

private def mixed_01111 : ℚ := (-64941/524288:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 1 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw107,pw296,pw297] (by decide +kernel) (gx:=gap32Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw298 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw299 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw298,pw298,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw300,pw301,pw301,pw301]⟩

private def gap35Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw302 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw303 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1631145/16777216:ℚ), (2777091/16777216:ℚ), (-2817163/4194304:ℚ)]

private def mixed_1 : ℚ := (-4336613/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw302,pw46,pw49,pw303] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)], ![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10000Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001110Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (24326051/33554432:ℚ) (6006412657117,6006412657141) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32714659/33554432:ℚ) (9606242264174,9606242264180) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34394205/33554432:ℚ) (10399565170912,10399565170918) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5587159/8388608:ℚ) (5251167970095,5251167970121) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7684311/8388608:ℚ) (8702354195353,8702354195364) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (8044329/8388608:ℚ) (9357364822342,9357364822350) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (6635735/8388608:ℚ) (6896828781336,6896828781357) (by decide +kernel)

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

private def shift_0000000 : Fin 3 → ℚ := ![(32545/524288:ℚ), (1631327/8388608:ℚ), (-3146127/4194304:ℚ)]

private def mixed_0000000 : ℚ := (3481/524288:ℚ)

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

private def pw24 := cornerPower qLo qHi (5170823/8388608:ℚ) (4644633687194,4644633687221) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8316551/8388608:ℚ) (9864196337975,9864196337979) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8460665/8388608:ℚ) (10136487764461,10136487764465) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower qLo qHi (364645/524288:ℚ) (5624086102183,5624086102207) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (495717/524288:ℚ) (9150149426644,9150149426652) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (520091/524288:ℚ) (9873418895230,9873418895234) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (397413/524288:ℚ) (6445919431154,6445919431176) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (19697145/33554432:ℚ) (4298572926509,4298572926536) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32280057/33554432:ℚ) (9404764101624,9404764101631) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32731655/33554432:ℚ) (9614153472716,9614153472721) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (21794297/33554432:ℚ) (5046228247483,5046228247509) (by decide +kernel)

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

private def shift_000000100 : Fin 3 → ℚ := ![(75549/1048576:ℚ), (3678281/16777216:ℚ), (-1503623/2097152:ℚ)]

private def mixed_000000100 : ℚ := (41/2048:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (7816141442623,7816141442661),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def pw40 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20190177/33554432:ℚ) (4470352755406,4470352755434) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32773089/33554432:ℚ) (9633450022999,9633450023004) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33287199/33554432:ℚ) (9874065345599,9874065345603) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (21238753/33554432:ℚ) (4843879798426,4843879798453) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw40,pw23,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw46 := cornerPower qLo qHi (2073171/4194304:ℚ) (3273122053906,3273122053934) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (4170323/4194304:ℚ) (9909531177975,9909531177979) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (4087213/4194304:ℚ) (9598352535265,9598352535271) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2204243/4194304:ℚ) (3607121648177,3607121648205) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw40,pw45,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (16094683/33554432:ℚ) (3120973160213,3120973160240) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32871899/33554432:ℚ) (9679525199218,9679525199223) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32139813/33554432:ℚ) (9340084945133,9340084945140) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (18191835/33554432:ℚ) (3789663575740,3789663575768) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw27,pw45,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0000001011 : Fin 3 → ℚ := ![(42991/524288:ℚ), (4023141/16777216:ℚ), (-358725/524288:ℚ)]

private def mixed_0000001011 : ℚ := (2347/65536:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw20,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw57 := cornerPower qLo qHi (3778481/8388608:ℚ) (2824960154134,2824960154161) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7972785/8388608:ℚ) (9225804972140,9225804972148) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7755855/8388608:ℚ) (8831120889093,8831120889103) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4827057/8388608:ℚ) (4164828812716,4164828812744) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw45,![pw57,pw58,pw59,pw60]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(83587/1048576:ℚ), (1955935/8388608:ℚ), (-1465009/2097152:ℚ)]

private def mixed_00000011 : ℚ := (7885/262144:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt9 pt3 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw20,pw20,pw62] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw63 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw63,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (13155295/33554432:ℚ) (2267128352088,2267128352113) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (29932511/33554432:ℚ) (8344016918654,8344016918667) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (28787745/33554432:ℚ) (7843917869953,7843917869969) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (21543903/33554432:ℚ) (4954647796610,4954647796636) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw66,pw67,pw68,pw69]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(80395/1048576:ℚ), (467137/2097152:ℚ), (-6055033/8388608:ℚ)]

private def mixed_000001 : ℚ := (22267/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw19,pw20,pw72] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw73 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw73,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (8841021/33554432:ℚ) (1207576025689,1207576025709) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (25618237/33554432:ℚ) (6519906395196,6519906395218) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (24713411/33554432:ℚ) (6158709493845,6158709493868) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw76,pw77,pw78,pw77]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(95975/4194304:ℚ), (3060281/16777216:ℚ), (-86575/131072:ℚ)]

private def mixed_00001 : ℚ := (215945/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw71,pw37,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def pw81 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (1788843/4194304:ℚ) (2590746422936,2590746422963) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4148139/4194304:ℚ) (9826112070237,9826112070241) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (3978325/4194304:ℚ) (9196229957656,9196229957664) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (2050987/4194304:ℚ) (3217784169213,3217784169241) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw27,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (15604197/33554432:ℚ) (2971573991554,2971573991582) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32381413/33554432:ℚ) (9451610968561,9451610968567) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31581723/33554432:ℚ) (9084335882782,9084335882791) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (18749925/33554432:ℚ) (3975576937353,3975576937381) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw86,pw45,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (1727759/4194304:ℚ) (2451937014729,2451937014755) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4087055/4194304:ℚ) (9597764449599,9597764449605) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (3908337/4194304:ℚ) (8941132436753,8941132436763) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (2120975/4194304:ℚ) (3393548040365,3393548040393) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw86,pw81,![pw91,pw92,pw93,pw94]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw71.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw95.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010000100 : Fin 3 → ℚ := ![(24157/262144:ℚ), (4321167/16777216:ℚ), (-680943/1048576:ℚ)]

private def mixed_00010000100 : ℚ := (907/16384:ℚ)

private def form_00010000100 : CornerBilinear := cornerBilinearOf 1 shift_00010000100 mixed_00010000100

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000100) (cross:=mixed_00010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000100) (ps:=profiles) box_00010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw20,pw19,pw96] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def pw97 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw98 := cornerPower qLo qHi (12054383/33554432:ℚ) (1973867048598,1973867048623) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (33025903/33554432:ℚ) (9751499020484,9751499020489) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (30937233/33554432:ℚ) (8792267066964,8792267066975) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15200111/33554432:ℚ) (2850535353192,2850535353220) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw86,pw97,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (1446067/4194304:ℚ) (1849268755063,1849268755087) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4067507/4194304:ℚ) (9525108269795,9525108269801) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3796813/4194304:ℚ) (8540142496377,8540142496389) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1970355/4194304:ℚ) (3019599581877,3019599581905) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw97,![pw102,pw103,pw104,pw105]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw106.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000011 : Fin 3 → ℚ := ![(51719/524288:ℚ), (559707/2097152:ℚ), (-331077/524288:ℚ)]

private def mixed_0001000011 : ℚ := (2213/32768:ℚ)

private def form_0001000011 : CornerBilinear := cornerBilinearOf 1 shift_0001000011 mixed_0001000011

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011) (cross:=mixed_0001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011) (ps:=profiles) box_0001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt10 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw20,pw19,pw108] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_omitted (r:=box_000100010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011 : RayRectangle := box_00010001.half false true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2254005459782,2254005459808),
    (6419674209098,6419674209153),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def box_00010001110 : RayRectangle := box_0001000111.half true false

private theorem check_00010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001110 :=
  adaptiveCornerCheck_omitted (r:=box_00010001110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2851796025968,2851796025995),
    (6666666666663,6666666666715),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001111 : RayRectangle := box_0001000111.half true true

private theorem check_00010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111 :=
  adaptiveCornerCheck_omitted (r:=box_00010001111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2254005459782,2254005459808),
    (6165745954114,6165745954171),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_split box_0001000111 true check_00010001110 check_00010001111

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half false false

private def box_000100100 : RayRectangle := box_00010010.half true false

private def pw109 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw110 := cornerPower qLo qHi (7067041/16777216:ℚ) (2540239462922,2540239462949) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (15455649/16777216:ℚ) (8780587731387,8780587731398) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (14953055/16777216:ℚ) (8332355286742,8332355286755) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (10212769/16777216:ℚ) (4553229179609,4553229179636) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw109,pw45,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (10598367/33554432:ℚ) (1609566531543,1609566531566) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (31569887/33554432:ℚ) (9078940357879,9078940357888) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (29247521/33554432:ℚ) (8043402864965,8043402864980) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16889823/33554432:ℚ) (3368863248534,3368863248561) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw109,pw97,![pw114,pw115,pw116,pw117]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw62.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100 : Fin 3 → ℚ := ![(53713/524288:ℚ), (283343/1048576:ℚ), (-656407/1048576:ℚ)]

private def mixed_000100100 : ℚ := (9673/131072:ℚ)

private def form_000100100 : CornerBilinear := cornerBilinearOf 1 shift_000100100 mixed_000100100

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100) (cross:=mixed_000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100) (ps:=profiles) box_000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw20,pw37,pw38] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_000100101 : RayRectangle := box_00010010.half true true

private def pw118 := cornerPower qLo qHi (8095747/33554432:ℚ) (1050259957019,1050259957038) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (33261571/33554432:ℚ) (9862019018977,9862019018981) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (29652989/33554432:ℚ) (8220854657204,8220854657218) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (12290051/33554432:ℚ) (2035379376500,2035379376525) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw70,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (3571539/16777216:ℚ) (861231613760,861231613778) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (16154451/16777216:ℚ) (9418087549452,9418087549459) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (14254253/16777216:ℚ) (7723667913540,7723667913556) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (6717267/16777216:ℚ) (2343873454931,2343873454956) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw109,pw70,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw126.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100101 : Fin 3 → ℚ := ![(130907/1048576:ℚ), (5080019/16777216:ℚ), (-1130637/2097152:ℚ)]

private def mixed_000100101 : ℚ := (4375/32768:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw20,pw71,pw127] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 true check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half false true

private def pw128 := cornerPower qLo qHi (6195825/33554432:ℚ) (687370792551,687370792566) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31361649/33554432:ℚ) (8984207273345,8984207273354) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (27358607/33554432:ℚ) (7235752546380,7235752546399) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14584433/33554432:ℚ) (2669715159583,2669715159610) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw128,pw129,pw130,pw131]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw126.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010011 : Fin 3 → ℚ := ![(132857/1048576:ℚ), (5024943/16777216:ℚ), (-1193379/2097152:ℚ)]

private def mixed_00010011 : ℚ := (15767/131072:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt12 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw19,pw71,pw56] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half true false

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010101 : RayRectangle := box_000101010.half true true

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 true check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw132 := cornerPower qLo qHi (3819819/33554432:ℚ) (319344634514,319344634525) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33179947/33554432:ℚ) (9823688207781,9823688207786) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (27637461/33554432:ℚ) (7352992744581,7352992744599) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (10111275/33554432:ℚ) (1493906247715,1493906247737) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw109,pw17,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (2918607/33554432:ℚ) (208463271902,208463271911) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (32278735/33554432:ℚ) (9404153639310,9404153639317) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (26441521/33554432:ℚ) (6855107959118,6855107959138) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (11307215/33554432:ℚ) (1783498882956,1783498882980) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw140.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000101011 : Fin 3 → ℚ := ![(193405/1048576:ℚ), (6156553/16777216:ℚ), (-313787/1048576:ℚ)]

private def mixed_000101011 : ℚ := (46041/131072:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw20,pw16,pw95] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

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

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_omitted (r:=box_000101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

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

private def pw142 := cornerPower qLo qHi (2501663/33554432:ℚ) (163275626730,163275626738) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (27667487/33554432:ℚ) (7365658188746,7365658188764) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (22664161/33554432:ℚ) (5369157600786,5369157600811) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (19278879/33554432:ℚ) (4154799437605,4154799437633) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw45,pw70,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(560127/2097152:ℚ), (6791421/16777216:ℚ), (-452415/2097152:ℚ)]

private def mixed_000110 : ℚ := (38757/65536:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt14 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw37,pw16,pw39] (by decide +kernel) (gx:=gap7Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw147 := cornerPower qLo qHi (84263/33554432:ℚ) (756690771,756690774) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (29275865/33554432:ℚ) (8055761029011,8055761029026) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (21055783/33554432:ℚ) (4777906797642,4777906797669) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (16692953/33554432:ℚ) (3306837604181,3306837604209) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0001110 : Fin 3 → ℚ := ![(941363/2097152:ℚ), (9483871/16777216:ℚ), (446905/1048576:ℚ)]

private def mixed_0001110 : ℚ := (172823/131072:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw79,pw108] (by decide +kernel) (gx:=gap7Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw152 := cornerPower qLo qHi (1399387/33554432:ℚ) (65020399322,65020399328) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (32856667/33554432:ℚ) (9672417217265,9672417217270) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (25863589/33554432:ℚ) (6619152607875,6619152607897) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (9787995/33554432:ℚ) (1418913961761,1418913961783) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1196607/33554432:ℚ) (50733392318,50733392322) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30556735/33554432:ℚ) (8621492569051,8621492569062) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (23969217/33554432:ℚ) (5867366922136,5867366922160) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (13779519/33554432:ℚ) (2439983546421,2439983546447) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (5897/33554432:ℚ) (11175772,11175775) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31463177/33554432:ℚ) (9030349285858,9030349285868) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (23062775/33554432:ℚ) (5519596797394,5519596797419) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (12588809/33554432:ℚ) (2114355691160,2114355691185) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw23,pw15,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw164.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_000111100 : Fin 3 → ℚ := ![(258043/524288:ℚ), (10267503/16777216:ℚ), (5861/4096:ℚ)]

private def mixed_000111100 : ℚ := (164255/65536:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw20,pw62,pw95] (by decide +kernel) (gx:=gap3Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_omitted (r:=box_000111101) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw166 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw167 := cornerPower qLo qHi (566889/16777216:ℚ) (46576678231,46576678236) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16210327/16777216:ℚ) (9469771266851,9469771266858) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (11052649/16777216:ℚ) (5160834967041,5160834967067) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (5724567/16777216:ℚ) (1819108339844,1819108339867) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw23,pw166,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (2932325/33554432:ℚ) (210018377752,210018377760) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (30622107/33554432:ℚ) (8650744723456,8650744723467) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (19709541/33554432:ℚ) (4302861387868,4302861387895) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (13844891/33554432:ℚ) (2458355925874,2458355925900) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw45,pw166,![pw171,pw172,pw173,pw174]⟩

private def gap20Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(298605/2097152:ℚ), (6650703/16777216:ℚ), (-1410809/1048576:ℚ)]

private def mixed_00011111 : ℚ := (-517677/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt28 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw19,pw61,pw55] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def box_001000000 : RayRectangle := box_00100000.half true false

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001 : RayRectangle := box_00100000.half true true

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw175 := cornerPower qLo qHi (3592823/33554432:ℚ) (289793464007,289793464017) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (38350217/33554432:ℚ) (12358229324616,12358229324637) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (28758647/33554432:ℚ) (7831355282653,7831355282668) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw70,![pw175,pw176,pw177,pw175]⟩

private def pw178 := cornerPower qLo qHi (5230655/16777216:ℚ) (1576700939095,1576700939118) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (19935169/16777216:ℚ) (13143581795466,13143581795494) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13619263/16777216:ℚ) (7185480705106,7185480705125) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw178,pw179,pw180,pw178]⟩

private def pw181 := cornerPower qLo qHi (1848023/8388608:ℚ) (909300288980,909300288998) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8637737/8388608:ℚ) (10474782027180,10474782027186) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (6042327/8388608:ℚ) (5945187383886,5945187383910) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (249129/8388608:ℚ) (37961316972,37961316977) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (14557435/33554432:ℚ) (2661886440681,2661886440708) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (35774213/33554432:ℚ) (11068632512984,11068632512994) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (22946043/33554432:ℚ) (5475382690558,5475382690583) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6168827/33554432:ℚ) (682629591934,682629591950) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw185,pw186,pw187,pw188]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw126.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(691891/4194304:ℚ), (1510807/4194304:ℚ), (-3861607/4194304:ℚ)]

private def mixed_001001 : ℚ := (-37107/131072:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw80,pw16,pw189] (by decide +kernel) (gx:=gap1Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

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

private def box_00101001 : RayRectangle := box_0010100.half false true

private def box_001010010 : RayRectangle := box_00101001.half true false

private theorem check_001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_omitted (r:=box_001010010) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(2398568731244,2398568731270),
    (6666666666663,6666666666715),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010011 : RayRectangle := box_00101001.half true true

private theorem check_001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_omitted (r:=box_001010011) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 true check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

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

private def pw190 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw190,pw191,pw190,pw190]⟩

private def pw192 := cornerPower qLo qHi (29445155/33554432:ℚ) (8129718227196,8129718227210) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (37663709/33554432:ℚ) (12009436528459,12009436528477) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (21056547/33554432:ℚ) (4778181576451,4778181576478) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw192,pw193,pw194,pw194]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(187269/2097152:ℚ), (5648203/16777216:ℚ), (-7328189/8388608:ℚ)]

private def mixed_00110 : ℚ := (-276359/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw195,pw62,pw18] (by decide +kernel) (gx:=gap1Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw196 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw196,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (2493417/16777216:ℚ) (487270313991,487270314004) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (10882025/16777216:ℚ) (5035132694132,5035132694158) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (10089495/16777216:ℚ) (4466427536285,4466427536312) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15076329/16777216:ℚ) (8441492551826,8441492551839) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw70,pw45,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(219839/2097152:ℚ), (3747687/16777216:ℚ), (-22553/32768:ℚ)]

private def mixed_01000 : ℚ := (99561/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw39,pw62,pw203] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw204 := cornerPower qLo qHi (6961977/33554432:ℚ) (826881319004,826881319021) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (26592455/33554432:ℚ) (6917231734171,6917231734191) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (15350585/33554432:ℚ) (2895390684594,2895390684621) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (18203847/33554432:ℚ) (3793630394161,3793630394189) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw70,pw166,![pw204,pw205,pw206,pw207]⟩

private def gap23Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01001 : Fin 3 → ℚ := ![(41163/1048576:ℚ), (5785587/16777216:ℚ), (-933917/2097152:ℚ)]

private def mixed_01001 : ℚ := (-175465/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt33 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw37,pw18,pw71] (by decide +kernel) (gx:=gap17Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw209 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw166,pw0,![pw209,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (2911469/8388608:ℚ) (1868902013076,1868902013100) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (5477139/8388608:ℚ) (5088223323945,5088223323971) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw166,pw166,![pw212,pw213,pw212,pw213]⟩

private def gap24Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-489595/4194304:ℚ), (1282835/4194304:ℚ), (-1271971/2097152:ℚ)]

private def mixed_0101 : ℚ := (-185609/1048576:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw62,pw214,pw215] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw216 := cornerPower qLo qHi (6271067/33554432:ℚ) (700648054234,700648054249) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (31477669/33554432:ℚ) (9036942661078,9036942661088) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (18853979/33554432:ℚ) (4010602265364,4010602265391) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (10506149/33554432:ℚ) (1587425559867,1587425559890) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (2447695/16777216:ℚ) (473184635588,473184635600) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (14329521/16777216:ℚ) (7788408737529,7788408737545) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (8739151/16777216:ℚ) (3556790926233,3556790926261) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8038065/16777216:ℚ) (3115272905399,3115272905427) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw97,pw166,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (8361713/33554432:ℚ) (1105470183769,1105470183789) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (29387023/33554432:ℚ) (8104294162251,8104294162265) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (16750321/33554432:ℚ) (3324867968683,3324867968711) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (12609807/33554432:ℚ) (2119948141033,2119948141058) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw97,pw17,![pw224,pw225,pw226,pw227]⟩

private def gap26Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000 : Fin 3 → ℚ := ![(134087/2097152:ℚ), (5992631/16777216:ℚ), (-875957/1048576:ℚ)]

private def mixed_01100000 : ℚ := (-127581/262144:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw19,pw108,pw55] (by decide +kernel) (gx:=gap13Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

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

private def pw228 := cornerPower qLo qHi (2983419/8388608:ℚ) (1942631526489,1942631526513) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (7502341/8388608:ℚ) (8377998042713,8377998042726) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (4031995/8388608:ℚ) (3131213027719,3131213027746) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2259461/8388608:ℚ) (1250462168967,1250462168987) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw97,pw70,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (14157407/33554432:ℚ) (2546886945677,2546886945703) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (27785633/33554432:ℚ) (7415572101729,7415572101747) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (11008417/33554432:ℚ) (1709379514668,1709379514691) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw70,pw70,![pw232,pw233,pw232,pw234]⟩

private def gap27Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(30565/2097152:ℚ), (5682065/16777216:ℚ), (-1657707/2097152:ℚ)]

private def mixed_0110001 : ℚ := (-19643/65536:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw71,pw127,pw96] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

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

private def pw235 := cornerPower qLo qHi (21480095/33554432:ℚ) (4931409408707,4931409408733) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (28851553/33554432:ℚ) (7871491940561,7871491940577) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (13091487/33554432:ℚ) (2249724207588,2249724207613) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (3685729/33554432:ℚ) (301760215168,301760215178) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw70,pw45,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (26170129/33554432:ℚ) (6743925486568,6743925486588) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (24161519/33554432:ℚ) (5942150969170,5942150969194) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (9392913/33554432:ℚ) (1329216219982,1329216220003) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (7384303/33554432:ℚ) (907782166617,907782166635) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw166,pw45,![pw239,pw240,pw241,pw242]⟩

private def gap28Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-489595/4194304:ℚ), (1282835/4194304:ℚ), (-6135645/8388608:ℚ)]

private def mixed_01110 : ℚ := (-6135/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt50 pt44 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw16,pw107,pw56] (by decide +kernel) (gx:=gap24Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw243 := cornerPower qLo qHi (20730561/16777216:ℚ) (13984406549532,13984406549567) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (12823871/16777216:ℚ) (6531812041573,6531812041595) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3953345/16777216:ℚ) (1011653014790,1011653014809) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw166,pw0,![pw243,pw244,pw245,pw245]⟩

private def pw246 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw247 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw246,pw246,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw248,pw249,pw249,pw249]⟩

private def gap29Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw250 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw251 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2554263/16777216:ℚ), (3700209/16777216:ℚ), (-11606899/16777216:ℚ)]

private def mixed_1 : ℚ := (-1999183/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw39,pw96,pw251] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001110Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10001Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (667883/2097152:ℚ) (1630742334729,1630742334752) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2477845/2097152:ℚ) (13026309213752,13026309213779) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1716459/2097152:ℚ) (7279706161429,7279706161448) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2124533/16777216:ℚ) (378063923230,378063923242) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14652683/16777216:ℚ) (8068631087808,8068631087822) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10513141/16777216:ℚ) (4767300984645,4767300984671) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(881275/16777216:ℚ), (2290845/8388608:ℚ), (-5319337/8388608:ℚ)]

private def mixed_0000 : ℚ := (339299/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (3943619/33554432:ℚ) (335903699490,335903699500) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (37999421/33554432:ℚ) (12179540615603,12179540615623) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (29109443/33554432:ℚ) (7983300196476,7983300196491) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (456255/2097152:ℚ) (891426497059,891426497077) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2165185/2097152:ℚ) (10519029299706,10519029299713) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1504831/2097152:ℚ) (5909354588033,5909354588057) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (980543/2097152:ℚ) (2997116367410,2997116367437) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (970459/33554432:ℚ) (36400133295,36400133299) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (32583973/33554432:ℚ) (9545491577003,9545491577009) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (26136283/33554432:ℚ) (6730106732073,6730106732093) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9359067/33554432:ℚ) (1321632828175,1321632828196) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(1868619/8388608:ℚ), (102127/262144:ℚ), (-896653/4194304:ℚ)]

private def mixed_000100 : ℚ := (51611/131072:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw37 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw38 := cornerPower qLo qHi (318171/8388608:ℚ) (55939919288,55939919293) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (8706779/8388608:ℚ) (10607793889458,10607793889465) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8070437/8388608:ℚ) (9405544979048,9405544979054) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (541981/4194304:ℚ) (390375105000,390375105011) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (3687709/4194304:ℚ) (8154464136432,8154464136446) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3652323/4194304:ℚ) (8030793374254,8030793374269) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (506595/4194304:ℚ) (350756720221,350756720232) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw41,pw42,pw43,pw44]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000101 : Fin 3 → ℚ := ![(812969/4194304:ℚ), (282785/1048576:ℚ), (-1382015/4194304:ℚ)]

private def mixed_000101 : ℚ := (-22501/262144:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (7674947/33554432:ℚ) (965061370529,965061370547) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (24452163/33554432:ℚ) (6055841051782,6055841051805) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (25879485/33554432:ℚ) (6625601698878,6625601698899) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (9102269/33554432:ℚ) (1264619545059,1264619545080) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00011 : Fin 3 → ℚ := ![(2424071/16777216:ℚ), (855205/4194304:ℚ), (-4111575/8388608:ℚ)]

private def mixed_00011 : ℚ := (-288085/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw18,pw35,pw53] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw55 := cornerPower qLo qHi (2752269/33554432:ℚ) (189949078360,189949078368) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (34209549/33554432:ℚ) (10311210540653,10311210540658) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32899315/33554432:ℚ) (9692323675240,9692323675245) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw54,![pw55,pw56,pw57,pw55]⟩

private def pw58 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw59 := cornerPower qLo qHi (2751277/33554432:ℚ) (189840577997,189840578005) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (32111405/33554432:ℚ) (9327003526962,9327003526969) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (30803155/33554432:ℚ) (8731949372048,8731949372059) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1443027/33554432:ℚ) (68263362708,68263362714) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw58,pw37,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (532961/4194304:ℚ) (380128039792,380128039803) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3940833/4194304:ℚ) (9059246896465,9059246896475) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (3923487/4194304:ℚ) (8996127535805,8996127535815) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8673/4194304:ℚ) (556138717,556138720) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw58,pw54,![pw63,pw64,pw65,pw66]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw35.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(918947/4194304:ℚ), (618559/2097152:ℚ), (-693617/1048576:ℚ)]

private def mixed_001000000 : ℚ := (-16413/65536:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw18,pw68,pw69] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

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

private def pw70 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (195101/2097152:ℚ) (231908448371,231908448380) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (2095645/2097152:ℚ) (9988612954962,9988612954965) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2033123/2097152:ℚ) (9520428372662,9520428372668) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (129565/2097152:ℚ) (121214601984,121214601991) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw54,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (4720647/33554432:ℚ) (446694680332,446694680344) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33032199/33554432:ℚ) (9754445643695,9754445643700) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33028089/33554432:ℚ) (9752522064307,9752522064311) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3672071/33554432:ℚ) (299989806686,299989806696) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw31,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw80 := cornerPower qLo qHi (3496983/33554432:ℚ) (277637087011,277637087021) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (32857111/33554432:ℚ) (9672624381696,9672624381702) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (32154601/33554432:ℚ) (9346897254328,9346897254335) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1399831/33554432:ℚ) (65053099797,65053099802) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw79,pw54,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (2556631/16777216:ℚ) (506994752088,506994752101) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16188119/16777216:ℚ) (9449216996450,9449216996457) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16317737/16777216:ℚ) (9569415345567,9569415345572) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1508055/16777216:ℚ) (219608644966,219608644975) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw79,pw31,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw89.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw90.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100000101 : Fin 3 → ℚ := ![(2076471/8388608:ℚ), (166169/524288:ℚ), (-1085143/1048576:ℚ)]

private def mixed_00100000101 : ℚ := (-539/1024:ℚ)

private def form_00100000101 : CornerBilinear := cornerBilinearOf 0 shift_00100000101 mixed_00100000101

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000101) (cross:=mixed_00100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000101) (ps:=profiles) box_00100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw68,pw68,pw91] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw92 := cornerPower qLo qHi (1477565/8388608:ℚ) (637839104292,637839104307) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (7769021/8388608:ℚ) (8854893370456,8854893370467) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (7959619/8388608:ℚ) (9201669422200,9201669422209) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (428989/8388608:ℚ) (89831176273,89831176279) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw58,pw31,![pw92,pw93,pw94,pw95]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw35.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000011 : Fin 3 → ℚ := ![(962583/4194304:ℚ), (78041/262144:ℚ), (-511049/524288:ℚ)]

private def mixed_0010000011 : ℚ := (-30293/65536:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw68,pw68,pw69] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw97 := cornerPower qLo qHi (7602411/33554432:ℚ) (950645250021,950645250039) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (28573931/33554432:ℚ) (7751780653502,7751780653519) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (30146325/33554432:ℚ) (8438682622228,8438682622241) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (786197/33554432:ℚ) (26071426528,26071426532) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw97,pw98,pw99,pw100]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(1466971/8388608:ℚ), (512581/2097152:ℚ), (-1814891/2097152:ℚ)]

private def mixed_00100001 : ℚ := (-26895/65536:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt8 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw47,pw47,pw91] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def box_00100010000 : RayRectangle := box_0010001000.half false false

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

private def box_00100010001 : RayRectangle := box_0010001000.half false true

private theorem check_00100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010001 :=
  adaptiveCornerCheck_omitted (r:=box_00100010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(299723761657,299723761667),
    (1975308641971,1975308642033),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_split box_0010001000 false check_00100010000 check_00100010001

private def box_0010001001 : RayRectangle := box_001000100.half true true

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def box_0010001010 : RayRectangle := box_001000101.half true false

private def pw101 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw102 := cornerPower qLo qHi (6777855/33554432:ℚ) (792489879408,792489879424) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31943679/33554432:ℚ) (9249906478396,9249906478404) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (33068033/33554432:ℚ) (9771222753316,9771222753321) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (4680703/33554432:ℚ) (440718793147,440718793159) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw79,pw101,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (7597351/33554432:ℚ) (949642593722,949642593740) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (30666023/33554432:ℚ) (8670416441346,8670416441358) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32248537/33554432:ℚ) (9390213037738,9390213037745) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3403047/33554432:ℚ) (265909827353,265909827362) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw58,pw101,![pw106,pw107,pw108,pw109]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw91.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001010 : Fin 3 → ℚ := ![(1856555/8388608:ℚ), (148287/524288:ℚ), (-953487/1048576:ℚ)]

private def mixed_0010001010 : ℚ := (-11249/32768:ℚ)

private def form_0010001010 : CornerBilinear := cornerBilinearOf 0 shift_0010001010 mixed_0010001010

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001010) (cross:=mixed_0010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001010) (ps:=profiles) box_0010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw47,pw68,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private def pw110 := cornerPower qLo qHi (8477071/33554432:ℚ) (1129739863816,1129739863835) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (31545743/33554432:ℚ) (9067937812108,9067937812117) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33465969/33554432:ℚ) (9958246236409,9958246236413) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (6379919/33554432:ℚ) (720021546396,720021546411) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw79,pw13,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (4657249/16777216:ℚ) (1311671335440,1311671335461) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (15143009/16777216:ℚ) (8500744046875,8500744046887) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (16314271/16777216:ℚ) (9566193935263,9566193935269) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2560097/16777216:ℚ) (508084572908,508084572922) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw114,pw115,pw116,pw117]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw96.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010001011 : Fin 3 → ℚ := ![(451433/2097152:ℚ), (282873/1048576:ℚ), (-919605/1048576:ℚ)]

private def mixed_0010001011 : ℚ := (-17931/65536:ℚ)

private def form_0010001011 : CornerBilinear := cornerBilinearOf 0 shift_0010001011 mixed_0010001011

private theorem check_0010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001011) (cross:=mixed_0010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001011) (ps:=profiles) box_0010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw47,pw68,pw118] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw119 := cornerPower qLo qHi (11020107/33554432:ℚ) (1712257456237,1712257456261) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (27797323/33554432:ℚ) (7420517614233,7420517614251) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30922933/33554432:ℚ) (8785826624406,8785826624417) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2631499/33554432:ℚ) (176909015552,176909015560) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw119,pw120,pw121,pw122]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw91.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100011 : Fin 3 → ℚ := ![(2520343/16777216:ℚ), (418459/2097152:ℚ), (-350323/524288:ℚ)]

private def mixed_00100011 : ℚ := (-6729/131072:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw89,pw68,pw45] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw123 := cornerPower qLo qHi (7322469/16777216:ℚ) (2687290833293,2687290833320) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (11516773/16777216:ℚ) (5508513532890,5508513532915) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (13649051/16777216:ℚ) (7210405994483,7210405994502) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1066139/16777216:ℚ) (126750233837,126750233844) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw123,pw124,pw125,pw126]⟩

private def gap16Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(2424071/16777216:ℚ), (855205/4194304:ℚ), (-3347151/4194304:ℚ)]

private def mixed_001001 : ℚ := (-71433/262144:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt23 pt9 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw128,pw89,pw48] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half false false

private theorem check_001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_omitted (r:=box_001010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010001 : RayRectangle := box_00101000.half false true

private def box_0010100010 : RayRectangle := box_001010001.half true false

private theorem check_0010100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100010 :=
  adaptiveCornerCheck_omitted (r:=box_0010100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100011 : RayRectangle := box_001010001.half true true

private theorem check_0010100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100011 :=
  adaptiveCornerCheck_omitted (r:=box_0010100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (3756064194031,3756064194101),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_split box_001010001 true check_0010100010 check_0010100011

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 false check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private def box_001010010 : RayRectangle := box_00101001.half false false

private theorem check_001010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_omitted (r:=box_001010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010011 : RayRectangle := box_00101001.half false true

private theorem check_001010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_omitted (r:=box_001010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 false check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def box_00101010 : RayRectangle := box_0010101.half true false

private def pw129 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw130 := cornerPower qLo qHi (12815011/33554432:ℚ) (2174886944169,2174886944194) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (29592227/33554432:ℚ) (8194171383534,8194171383548) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33322333/33554432:ℚ) (9890588743575,9890588743578) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (8620707/33554432:ℚ) (1160229827405,1160229827425) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw58,pw129,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (14571057/33554432:ℚ) (2665835406375,2665835406402) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (27153969/33554432:ℚ) (7150158637723,7150158637742) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (31566287/33554432:ℚ) (9077299506892,9077299506901) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6182449/33554432:ℚ) (685020278844,685020278859) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw22,pw129,![pw134,pw135,pw136,pw137]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00101010 : Fin 3 → ℚ := ![(3230599/16777216:ℚ), (492417/2097152:ℚ), (-439105/524288:ℚ)]

private def mixed_00101010 : ℚ := (-50437/262144:ℚ)

private def form_00101010 : CornerBilinear := cornerBilinearOf 0 shift_00101010 mixed_00101010

private theorem check_00101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101010) (cross:=mixed_00101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101010) (ps:=profiles) box_00101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw128,pw68,pw48] (by decide +kernel) (gx:=gap11Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00101011 : RayRectangle := box_0010101.half true true

private def box_001010110 : RayRectangle := box_00101011.half false false

private theorem check_001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010110 :=
  adaptiveCornerCheck_omitted (r:=box_001010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010111 : RayRectangle := box_00101011.half false true

private theorem check_001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010111 :=
  adaptiveCornerCheck_omitted (r:=box_001010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_split box_00101011 false check_001010110 check_001010111

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw138 := cornerPower qLo qHi (9088219/16777216:ℚ) (3784581142107,3784581142134) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13282523/16777216:ℚ) (6905934942682,6905934942702) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16077605/16777216:ℚ) (9347177838413,9347177838420) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4893915/16777216:ℚ) (1418876050947,1418876050968) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (21859501/33554432:ℚ) (5070177775492,5070177775518) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (28472147/33554432:ℚ) (7708060965119,7708060965136) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5082285/33554432:ℚ) (502135237297,502135237310) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw142,pw142,pw143,pw144]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(2213643/16777216:ℚ), (627705/4194304:ℚ), (-3136723/4194304:ℚ)]

private def mixed_001011 : ℚ := (-7279/131072:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw17,pw47,pw145] (by decide +kernel) (gx:=gap4Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_omitted (r:=box_001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100001 : RayRectangle := box_00110000.half true true

private def pw146 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw147 := cornerPower qLo qHi (9793907/16777216:ℚ) (4260817693165,4260817693192) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16085363/16777216:ℚ) (9354327561183,9354327561190) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (17469069/16777216:ℚ) (10661440236648,10661440236655) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw146,![pw147,pw148,pw149,pw147]⟩

private def pw150 := cornerPower qLo qHi (23166169/33554432:ℚ) (5558868421233,5558868421257) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31554777/33554432:ℚ) (9072054076134,9072054076143) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (35554087/33554432:ℚ) (10960879048292,10960879048302) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw150,pw151,pw152,pw150]⟩

private def pw153 := cornerPower qLo qHi (10212535/16777216:ℚ) (4553063828185,4553063828212) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (15455415/16777216:ℚ) (8780377029092,8780377029103) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (17050441/16777216:ℚ) (10259345452565,10259345452570) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (9163959/16777216:ℚ) (3834692874885,3834692874913) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw79,pw146,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (24018663/33554432:ℚ) (5886562510954,5886562510978) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (30310119/33554432:ℚ) (8511468369672,8511468369684) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (34701593/33554432:ℚ) (10547260975748,10547260975755) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (21921511/33554432:ℚ) (5092992945463,5092992945489) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw79,pw22,![pw157,pw158,pw159,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw89.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw161.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001100001 : Fin 3 → ℚ := ![(2904121/16777216:ℚ), (143755/524288:ℚ), (-1725011/2097152:ℚ)]

private def mixed_001100001 : ℚ := (-7619/65536:ℚ)

private def form_001100001 : CornerBilinear := cornerBilinearOf 0 shift_001100001 mixed_001100001

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100001) (cross:=mixed_001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100001) (ps:=profiles) box_001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw47,pw18,pw162] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def box_001100010 : RayRectangle := box_00110001.half true false

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_omitted (r:=box_001100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100011 : RayRectangle := box_00110001.half true true

private theorem check_001100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100011 :=
  adaptiveCornerCheck_omitted (r:=box_001100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_split box_00110001 true check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_omitted (r:=box_001100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100101 : RayRectangle := box_00110010.half true true

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_omitted (r:=box_001100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2398568731244,2398568731270),
    (4444444444440,4444444444509),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def pw163 := cornerPower qLo qHi (15208583/16777216:ℚ) (8559161793448,8559161793460) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (18345849/16777216:ℚ) (11521922387709,11521922387723) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw163,pw163,pw164,pw163]⟩

private def pw165 := cornerPower qLo qHi (12438783/16777216:ℚ) (6223673421501,6223673421523) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (14535935/16777216:ℚ) (7966974210698,7966974210713) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (16921345/16777216:ℚ) (10136502006211,10136502006215) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (10341631/16777216:ℚ) (4644623009638,4644623009665) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw58,pw22,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (32275533/33554432:ℚ) (9402675106632,9402675106639) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (28081229/33554432:ℚ) (7540998561821,7540998561839) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (34833331/33554432:ℚ) (10610794366798,10610794366805) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw58,pw0,![pw169,pw170,pw171,pw170]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0011010 : Fin 3 → ℚ := ![(2600071/8388608:ℚ), (826665/2097152:ℚ), (-4232453/4194304:ℚ)]

private def mixed_0011010 : ℚ := (-73485/262144:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw47,pw172,pw89] (by decide +kernel) (gx:=gap6Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half false true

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
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw173 := cornerPower qLo qHi (25502751/33554432:ℚ) (6473383460573,6473383460595) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (33217505/33554432:ℚ) (9841318685022,9841318685026) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (17114143/33554432:ℚ) (3440054392136,3440054392164) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw173,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (1250169/2097152:ℚ) (4404741732827,4404741732855) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1512313/2097152:ℚ) (5955990414908,5955990414932) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1895559/2097152:ℚ) (8519848479336,8519848479348) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (463737/2097152:ℚ) (914706764068,914706764085) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw146,pw3,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (13670239/16777216:ℚ) (7228154562307,7228154562326) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (11573087/16777216:ℚ) (5551265807739,5551265807764) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (15689889/16777216:ℚ) (8992440065070,8992440065080) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7378783/16777216:ℚ) (2720120558352,2720120558379) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw146,pw22,![pw180,pw181,pw182,pw183]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw161.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw184 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0011100 : Fin 3 → ℚ := ![(608335/4194304:ℚ), (18363/131072:ℚ), (-3200775/4194304:ℚ)]

private def mixed_0011100 : ℚ := (-11461/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw184,pw68,pw185] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw186 := cornerPower qLo qHi (17366925/16777216:ℚ) (10562804564221,10562804564228) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (11075469/16777216:ℚ) (5177733551649,5177733551675) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (16187507/16777216:ℚ) (9448650802734,9448650802740) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw146,pw0,![pw186,pw187,pw188,pw187]⟩

private def pw189 := cornerPower qLo qHi (36653145/33554432:ℚ) (11502740082425,11502740082439) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (19875929/33554432:ℚ) (4360576773227,4360576773254) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (30455719/33554432:ℚ) (8576362670763,8576362670775) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw189,pw190,pw191,pw190]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(2534163/16777216:ℚ), (302853/2097152:ℚ), (-1663757/2097152:ℚ)]

private def mixed_001111 : ℚ := (-31249/524288:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt28 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw15,pw47,pw192] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw193 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw193,pw194,pw193,pw195]⟩

private def pw196 := cornerPower qLo qHi (7439443/16777216:ℚ) (2755648219357,2755648219384) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (9337773/16777216:ℚ) (3950609987007,3950609987034) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw196,pw196,pw197,pw197]⟩

private def gap26Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw199 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw200 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(949165/8388608:ℚ), (1184669/8388608:ℚ), (-5068943/8388608:ℚ)]

private def mixed_010 : ℚ := (-943845/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw47,pw199,pw200] (by decide +kernel) (gx:=gap5Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw201 := cornerPower qLo qHi (11196127/33554432:ℚ) (1755807038267,1755807038290) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (19584735/33554432:ℚ) (4259756203686,4259756203713) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (22358305/33554432:ℚ) (5254769279117,5254769279143) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (13969697/33554432:ℚ) (2493572881454,2493572881480) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (25575551/33554432:ℚ) (6502696238576,6502696238598) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (17186943/33554432:ℚ) (3463276423121,3463276423148) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (24756097/33554432:ℚ) (6175578161043,6175578161066) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (409727/33554432:ℚ) (9280301434,9280301438) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw205,pw206,pw207,pw208]⟩

private def gap27Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2059909/16777216:ℚ), (168281/1048576:ℚ), (-3092843/4194304:ℚ)]

private def mixed_01100 : ℚ := (-97435/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt28 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw15,pw35,pw127] (by decide +kernel) (gx:=gap2Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw209 := cornerPower qLo qHi (5073787/4194304:ℚ) (13521738656235,13521738656265) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1928059/4194304:ℚ) (2917510415085,2917510415112) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3314821/4194304:ℚ) (6886794323423,6886794323443) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw209,pw210,pw211,pw210]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(2721461/16777216:ℚ), (699355/4194304:ℚ), (-3423619/4194304:ℚ)]

private def mixed_01101 : ℚ := (-221101/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt40 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw212,pw53,pw89,pw213] (by decide +kernel) (gx:=gap2Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw214 := cornerPower qLo qHi (22342363/16777216:ℚ) (15746496060761,15746496060812) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5565147/16777216:ℚ) (1739471875667,1739471875691) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (11212069/16777216:ℚ) (5279313605312,5279313605338) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw214,pw215,pw216,pw215]⟩

private def gap28Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(949165/8388608:ℚ), (511545/4194304:ℚ), (-814289/1048576:ℚ)]

private def mixed_0111 : ℚ := (-411671/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw217,pw213,pw184,pw198] (by decide +kernel) (gx:=gap3Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw218 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw219 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw218,pw218,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw220,pw221,pw221,pw221]⟩

private def gap29Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(452961/16777216:ℚ), (692985/16777216:ℚ), (-11583255/16777216:ℚ)]

private def mixed_1 : ℚ := (-2011005/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw53,pw192,pw223] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)], ![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10001Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)], ![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)], ![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10000Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001110Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10001Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

