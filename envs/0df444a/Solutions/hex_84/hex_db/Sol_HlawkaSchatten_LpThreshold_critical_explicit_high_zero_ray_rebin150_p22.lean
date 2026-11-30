-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:10:01.436252+00:00
-- url     : https://prove2.me/submissions/335aa739-11e5-47fe-800f-4e2a79967150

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

namespace HlawkaExplicitHighZeroBox10101111Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩,
  ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (28096571/33554432:ℚ) (7547529613258,7547529613275) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (39012293/33554432:ℚ) (12698087311953,12698087311976) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (12561573/33554432:ℚ) (2107109984680,2107109984705) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (37770075/33554432:ℚ) (12063236222009,12063236222027) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (29338789/33554432:ℚ) (8083221311610,8083221311624) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2566741/4194304:ℚ) (4591584645046,4591584645074) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3724715/4194304:ℚ) (8284541272045,8284541272059) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4663893/4194304:ℚ) (11831745497043,11831745497060) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (656399/4194304:ℚ) (528841337699,528841337712) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3537905/4194304:ℚ) (7635711263848,7635711263864) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2753551/4194304:ℚ) (5132411949619,5132411949645) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(-312447/16777216:ℚ), (1330489/8388608:ℚ), (-3320933/4194304:ℚ)]

private def mixed_0000 : ℚ := (126131/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (628935/4194304:ℚ) (494202670831,494202670844) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (4613945/4194304:ℚ) (11631541466107,11631541466122) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3774663/4194304:ℚ) (8461311617902,8461311617914) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (545707/2097152:ℚ) (1183911844958,1183911844978) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2075733/2097152:ℚ) (9838606086297,9838606086301) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1594283/2097152:ℚ) (6475707772626,6475707772648) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1069995/2097152:ℚ) (3441895055573,3441895055600) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1475053/33554432:ℚ) (70680138539,70680138544) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (32079379/33554432:ℚ) (9312264194918,9312264194926) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (26640877/33554432:ℚ) (6937205814060,6937205814080) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9863661/33554432:ℚ) (1436338524459,1436338524481) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(1148231/16777216:ℚ), (911711/4194304:ℚ), (-2240453/4194304:ℚ)]

private def mixed_000100 : ℚ := (136917/524288:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw38 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw39 := cornerPower qLo qHi (1533741/33554432:ℚ) (75188883173,75188883179) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (35088173/33554432:ℚ) (10734096407363,10734096407371) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32020691/33554432:ℚ) (9285276540981,9285276540989) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (5062363/33554432:ℚ) (499019110376,499019110389) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (30228187/33554432:ℚ) (8475031104544,8475031104557) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (28492069/33554432:ℚ) (7716610957180,7716610957197) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3326245/33554432:ℚ) (256461114635,256461114644) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw38,![pw42,pw43,pw44,pw45]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(1128987/16777216:ℚ), (332841/2097152:ℚ), (-2259697/4194304:ℚ)]

private def mixed_000101 : ℚ := (27805/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (4369201/16777216:ℚ) (1185435926510,1185435926530) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (12757809/16777216:ℚ) (6478560776582,6478560776604) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (12408015/16777216:ℚ) (6199291229719,6199291229742) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (4019407/16777216:ℚ) (1038577670229,1038577670248) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw54 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(42921/1048576:ℚ), (518265/4194304:ℚ), (-749103/1048576:ℚ)]

private def mixed_00011 : ℚ := (-195919/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw17,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw56 := cornerPower qLo qHi (5107029/33554432:ℚ) (506015562824,506015562837) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (34467157/33554432:ℚ) (10434548034765,10434548034771) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32641707/33554432:ℚ) (9572312261264,9572312261270) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (8646315/33554432:ℚ) (1165697126087,1165697126107) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (29617835/33554432:ℚ) (8205413082201,8205413082214) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (29102421/33554432:ℚ) (7980248103650,7980248103666) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (257707/33554432:ℚ) (4450417655,4450417658) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1128987/16777216:ℚ), (332841/2097152:ℚ), (-189849/262144:ℚ)]

private def mixed_0010000 : ℚ := (-1333/65536:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw64,pw54,pw46] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw65 := cornerPower qLo qHi (8836331/33554432:ℚ) (1206560861005,1206560861025) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (34002155/33554432:ℚ) (10212308311178,10212308311183) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33106709/33554432:ℚ) (9789342395195,9789342395199) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (12340983/33554432:ℚ) (2048764648199,2048764648223) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (29118199/33554432:ℚ) (7987106570966,7987106570981) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (29602057/33554432:ℚ) (8198485998976,8198485998989) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3952375/33554432:ℚ) (337086540658,337086540669) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw72.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1103809/16777216:ℚ), (19387/131072:ℚ), (-746807/1048576:ℚ)]

private def mixed_0010001 : ℚ := (17317/262144:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw73,pw54,pw53] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private theorem check_00100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def pw74 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (4556947/16777216:ℚ) (1267180396268,1267180396288) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (16615571/16777216:ℚ) (9847723052744,9847723052748) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (16414573/16777216:ℚ) (9659579485528,9659579485533) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (4032659/16777216:ℚ) (1044010121232,1044010121251) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw74,pw13,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower qLo qHi (13096555/33554432:ℚ) (2251104735107,2251104735133) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33019499/33554432:ℚ) (9748502188722,9748502188726) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33040789/33554432:ℚ) (9758466423518,9758466423523) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (12047979/33554432:ℚ) (1972205260159,1972205260183) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw74,pw79,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw85 := cornerPower qLo qHi (4757229/16777216:ℚ) (1356580818971,1356580818992) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16291565/16777216:ℚ) (9545100161934,9545100161940) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16214291/16777216:ℚ) (9473441819099,9473441819105) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3708653/16777216:ℚ) (914221064505,914221064522) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw84,pw13,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (3373439/8388608:ℚ) (2360270774311,2360270774337) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (8092031/8388608:ℚ) (9445463883825,9445463883831) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (8160897/8388608:ℚ) (9573186558493,9573186558499) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2849151/8388608:ℚ) (1805897550734,1805897550758) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw84,pw79,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw94.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010001 : Fin 3 → ℚ := ![(1501327/8388608:ℚ), (58499/262144:ℚ), (-222657/262144:ℚ)]

private def mixed_0010010001 : ℚ := (3363/65536:ℚ)

private def form_0010010001 : CornerBilinear := cornerBilinearOf 0 shift_0010010001 mixed_0010010001

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001) (cross:=mixed_0010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001) (ps:=profiles) box_0010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw54,pw54,pw34] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def box_0010010010 : RayRectangle := box_001001001.half false false

private def box_00100100100 : RayRectangle := box_0010010010.half true false

private theorem check_00100100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100101 : RayRectangle := box_0010010010.half true true

private theorem check_00100100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2851796025968,2851796025995),
    (5904169184603,5904169184663),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_split box_0010010010 true check_00100100100 check_00100100101

private def box_0010010011 : RayRectangle := box_001001001.half false true

private theorem check_0010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5064145854069,5064145854135),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def pw96 := cornerPower qLo qHi (8706823/16777216:ℚ) (3535959618139,3535959618167) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16046855/16777216:ℚ) (9318858690205,9318858690212) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16459001/16777216:ℚ) (9701050811738,9701050811743) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (7658247/16777216:ℚ) (2885205739323,2885205739350) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw84,pw3,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw101 := cornerPower qLo qHi (1306185/4194304:ℚ) (1573875907544,1573875907567) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3927625/4194304:ℚ) (9011170270334,9011170270344) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3936695/4194304:ℚ) (9044174575827,9044174575836) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (781897/4194304:ℚ) (697836110750,697836110766) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw100,pw13,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (4588075/8388608:ℚ) (3842781499658,3842781499685) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7733803/8388608:ℚ) (8791356742089,8791356742099) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7994837/8388608:ℚ) (9266282338731,9266282338739) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3539499/8388608:ℚ) (2547054890074,2547054890101) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw100,pw3,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00100101 : Fin 3 → ℚ := ![(148887/2097152:ℚ), (58593/524288:ℚ), (-939841/1048576:ℚ)]

private def mixed_00100101 : ℚ := (-227/16384:ℚ)

private def form_00100101 : CornerBilinear := cornerBilinearOf 0 shift_00100101 mixed_00100101

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101) (cross:=mixed_00100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101) (ps:=profiles) box_00100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw54,pw54,pw111] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw112 := cornerPower qLo qHi (19950793/33554432:ℚ) (4386637495516,4386637495543) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (28339401/33554432:ℚ) (7651179293511,7651179293528) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (30380855/33554432:ℚ) (8542972868800,8542972868812) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (11562185/33554432:ℚ) (1847659914569,1847659914593) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw112,pw113,pw114,pw115]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw117 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(-1061035/16777216:ℚ), (-87361/2097152:ℚ), (-828723/2097152:ℚ)]

private def mixed_0010011 : ℚ := (146505/262144:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt13 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw94,pw47,pw117] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def pw118 := cornerPower qLo qHi (11931115/16777216:ℚ) (5825912419263,5825912419287) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (13234709/16777216:ℚ) (6866574656045,6866574656066) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (3542507/16777216:ℚ) (850162175466,850162175483) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw118,pw118,pw119,pw120]⟩

private def gap13Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00101 : Fin 3 → ℚ := ![(42921/1048576:ℚ), (518265/4194304:ℚ), (-56297/65536:ℚ)]

private def mixed_00101 : ℚ := (-117699/1048576:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt21 pt9 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw36,pw36,pw34] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private def box_0011000000 : RayRectangle := box_001100000.half false false

private def box_00110000000 : RayRectangle := box_0011000000.half true false

private theorem check_00110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000000 :=
  adaptiveCornerCheck_omitted (r:=box_00110000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(3499936163738,3499936163766),
    (6419674209098,6419674209153),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110000001 : RayRectangle := box_0011000000.half true true

private theorem check_00110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000001 :=
  adaptiveCornerCheck_omitted (r:=box_00110000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(4195786660534,4195786660562),
    (6907329645557,6907329645606),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_split box_0011000000 true check_00110000000 check_00110000001

private def box_0011000001 : RayRectangle := box_001100000.half false true

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_omitted (r:=box_0011000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6165745954114,6165745954171),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 false check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half false false

private def box_00110000100 : RayRectangle := box_0011000010.half false false

private def box_001100001000 : RayRectangle := box_00110000100.half true false

private theorem check_001100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001000 :=
  adaptiveCornerCheck_omitted (r:=box_001100001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(5032896847427,5032896847453),
    (7484547983565,7484547983607),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100001001 : RayRectangle := box_00110000100.half true true

private theorem check_001100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(5823155146076,5823155146100),
    (7924470231221,7924470231258),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000100 :=
  adaptiveCornerCheck_split box_00110000100 true check_001100001000 check_001100001001

private def box_00110000101 : RayRectangle := box_0011000010.half false true

private theorem check_00110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000101 :=
  adaptiveCornerCheck_omitted (r:=box_00110000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5226462785597,5226462785623),
    (7371682281898,7371682281942),
    (8347703019937,8347703019968)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_split box_0011000010 false check_00110000100 check_00110000101

private def box_0011000011 : RayRectangle := box_001100001.half false true

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7142184228789,7142184228836),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 false check_0011000010 check_0011000011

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

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half false false

private def box_0011001000 : RayRectangle := box_001100100.half true false

private def box_00110010000 : RayRectangle := box_0011001000.half false false

private def pw122 := cornerPower qLo qHi (6198651/8388608:ℚ) (6190809974585,6190809974608) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (8295803/8388608:ℚ) (9825220401079,9825220401083) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8481413/8388608:ℚ) (10175914381258,10175914381262) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw122,pw123,pw124,pw122]⟩

private def pw125 := cornerPower qLo qHi (28711111/33554432:ℚ) (7810848381217,7810848381233) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32905415/33554432:ℚ) (9695172156920,9695172156925) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (34203449/33554432:ℚ) (10308296547805,10308296547810) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw100,![pw125,pw126,pw127,pw125]⟩

private def pw128 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (25028477/33554432:ℚ) (6283617737687,6283617737710) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32892797/33554432:ℚ) (9689280343931,9689280343936) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33691779/33554432:ℚ) (10064954255776,10064954255780) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (24504189/33554432:ℚ) (6076275678671,6076275678695) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw128,pw22,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (7236691/8388608:ℚ) (7912702903728,7912702903744) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8154195/8388608:ℚ) (9560728863293,9560728863299) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8491949/8388608:ℚ) (10195957150399,10195957150403) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7105619/8388608:ℚ) (7686758733079,7686758733095) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw128,pw100,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw138.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw32.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010000 : Fin 3 → ℚ := ![(598651/8388608:ℚ), (38951/262144:ℚ), (-1933275/2097152:ℚ)]

private def mixed_00110010000 : ℚ := (-445/8192:ℚ)

private def form_00110010000 : CornerBilinear := cornerBilinearOf 0 shift_00110010000 mixed_00110010000

private theorem check_00110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010000) (cross:=mixed_00110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010000) (ps:=profiles) box_00110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw54,pw73,pw17] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00110010001 : RayRectangle := box_0011001000.half false true

private theorem check_00110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010001 :=
  adaptiveCornerCheck_omitted (r:=box_00110010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6869504839134,6869504839154),
    (8243344026051,8243344026083),
    (9151649036351,9151649036368)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_split box_0011001000 false check_00110010000 check_00110010001

private def box_0011001001 : RayRectangle := box_001100100.half true true

private def pw139 := cornerPower qLo qHi (4080251/4194304:ℚ) (9572452165432,9572452165438) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (4308357/4194304:ℚ) (10434403606379,10434403606385) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw139,pw139,pw140,pw139]⟩

private def pw141 := cornerPower qLo qHi (14591307/16777216:ℚ) (8015129388205,8015129388220) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16164171/16777216:ℚ) (9427070772684,9427070772691) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16865973/16777216:ℚ) (10083979385824,10083979385827) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14067019/16777216:ℚ) (7563487990936,7563487990954) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw74,pw100,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (33116675/33554432:ℚ) (9794013457022,9794013457026) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32068099/33554432:ℚ) (9307074847367,9307074847375) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33992189/33554432:ℚ) (10207564579500,10207564579504) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw145,pw146,pw147,pw146]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw47.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw17.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001001 : Fin 3 → ℚ := ![(75189/1048576:ℚ), (74933/524288:ℚ), (-1934993/2097152:ℚ)]

private def mixed_0011001001 : ℚ := (-791/16384:ℚ)

private def form_0011001001 : CornerBilinear := cornerBilinearOf 0 shift_0011001001 mixed_0011001001

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001001) (cross:=mixed_0011001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001001) (ps:=profiles) box_0011001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw54,pw73,pw54] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 true check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half false true

private def box_0011001010 : RayRectangle := box_001100101.half true false

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_omitted (r:=box_0011001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011001011 : RayRectangle := box_001100101.half true true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 true check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 false check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half false false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (7816141442623,7816141442661),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half false true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (7596218781107,7596218781148),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 false check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw148 := cornerPower qLo qHi (26157669/33554432:ℚ) (6738837060746,6738837060767) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30351973/33554432:ℚ) (8530104173989,8530104174002) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32562587/33554432:ℚ) (9535563630453,9535563630459) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (21963365/33554432:ℚ) (5108413533652,5108413533678) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw100,pw22,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (28080525/33554432:ℚ) (7540698920839,7540698920856) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (30639731/33554432:ℚ) (8658637230830,8658637230841) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (19691917/33554432:ℚ) (4296764745637,4296764745664) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw152,pw152,pw153,pw154]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011010 : Fin 3 → ℚ := ![(7387285/16777216:ℚ), (1147385/2097152:ℚ), (-2940803/2097152:ℚ)]

private def mixed_0011010 : ℚ := (-324363/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt30 pt21 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw94,pw54,pw155] (by decide +kernel) (gx:=gap12Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw156 := cornerPower qLo qHi (70191/65536:ℚ) (11148957466708,11148957466719) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (53807/65536:ℚ) (7315802720666,7315802720684) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (60881/65536:ℚ) (8897830470485,8897830470495) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw156,pw157,pw158,pw157]⟩

private def pw159 := cornerPower qLo qHi (9960167/8388608:ℚ) (13128082719500,13128082719527) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (5765863/8388608:ℚ) (5519853604586,5519853604611) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (6817049/8388608:ℚ) (7197889999338,7197889999357) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw159,pw160,pw161,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111 : Fin 3 → ℚ := ![(263357/4194304:ℚ), (137153/2097152:ℚ), (-1893177/2097152:ℚ)]

private def mixed_00111 : ℚ := (8561/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt32 pt22 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw94,pw15] (by decide +kernel) (gx:=gap4Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw162 := cornerPower qLo qHi (13527241/33554432:ℚ) (2369560721782,2369560721808) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (20027191/33554432:ℚ) (4413291253347,4413291253374) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (47081673/33554432:ℚ) (17106105491845,17106105491910) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw162,pw163,pw162,pw164]⟩

private def pw165 := cornerPower qLo qHi (8169949/16777216:ℚ) (3196673980626,3196673980653) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (8607267/16777216:ℚ) (3472092569152,3472092569180) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw165,pw165,pw166,pw166]⟩

private def gap20Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw167 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(218659/8388608:ℚ), (98389/1048576:ℚ), (-13089923/16777216:ℚ)]

private def mixed_010 : ℚ := (-594809/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw36,pw32,pw167] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def pw168 := cornerPower qLo qHi (11963177/8388608:ℚ) (17552237015188,17552237015258) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3574569/8388608:ℚ) (2587169844240,2587169844267) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4814039/8388608:ℚ) (4147040483535,4147040483563) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw168,pw169,pw170,pw169]⟩

private def gap21Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_011 : Fin 3 → ℚ := ![(218659/8388608:ℚ), (98389/1048576:ℚ), (-7367797/8388608:ℚ)]

private def mixed_011 : ℚ := (-25659/524288:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 0 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw172,pw15,pw55] (by decide +kernel) (gx:=gap5Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw173 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw174 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw173,pw173,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (33202345/16777216:ℚ) (29502602619490,29502602619708) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (352087/16777216:ℚ) (21893849357,21893849361) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw175,pw176,pw176,pw176]⟩

private def gap22Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw177 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-771035/33554432:ℚ), (362301/8388608:ℚ), (-27825517/33554432:ℚ)]

private def mixed_1 : ℚ := (-312421/2097152:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw116,pw178,pw177] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10101111Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10011011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)]⟩,
  ⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩,
  ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (10234489/33554432:ℚ) (1522862276899,1522862276921) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (40097159/33554432:ℚ) (13262291856818,13262291856846) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (27011705/33554432:ℚ) (7090875677931,7090875677950) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1891379/16777216:ℚ) (314447780766,314447780777) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14885837/16777216:ℚ) (8273066755379,8273066755393) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10279987/16777216:ℚ) (4600819108148,4600819108175) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(-80679/16777216:ℚ), (2261507/8388608:ℚ), (-2900157/4194304:ℚ)]

private def mixed_0000 : ℚ := (162315/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (2458055/33554432:ℚ) (158787630993,158787631000) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (36012487/33554432:ℚ) (11185707458485,11185707458496) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31096377/33554432:ℚ) (8864059906025,8864059906035) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (4519115/16777216:ℚ) (1250546817110,1250546817131) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12907723/16777216:ℚ) (6599634883692,6599634883713) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12258101/16777216:ℚ) (6080997720915,6080997720938) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3869493/16777216:ℚ) (977855196512,977855196530) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(1158811/16777216:ℚ), (1808433/8388608:ℚ), (-570103/1048576:ℚ)]

private def mixed_0001 : ℚ := (-32111/1048576:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (2916743/16777216:ℚ) (624756880953,624756880968) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17596807/16777216:ℚ) (10785266314099,10785266314107) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (15957625/16777216:ℚ) (9236862204533,9236862204541) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (2827839/16777216:ℚ) (594844744906,594844744920) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15410751/16777216:ℚ) (8740194088135,8740194088146) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (13949377/16777216:ℚ) (7463479560269,7463479560287) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1366465/16777216:ℚ) (187837996900,187837996908) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (2261017/8388608:ℚ) (1251827323295,1251827323316) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7503897/8388608:ℚ) (8380752261155,8380752261168) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7176167/8388608:ℚ) (7808070415860,7808070415876) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (163865/8388608:ℚ) (19542325047,19542325051) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1528669/16777216:ℚ), (996681/4194304:ℚ), (-1330115/2097152:ℚ)]

private def mixed_0010000 : ℚ := (-12959/524288:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw49 := cornerPower qLo qHi (9368095/33554432:ℚ) (1323654037528,1323654037549) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34533919/33554432:ℚ) (10466600572118,10466600572124) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32574945/33554432:ℚ) (9541300075689,9541300075695) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (12581337/33554432:ℚ) (2112366970190,2112366970215) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (29358553/33554432:ℚ) (8091853515205,8091853515219) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (29361703/33554432:ℚ) (8093229635942,8093229635956) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4192729/33554432:ℚ) (370149961950,370149961962) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1646651/16777216:ℚ), (493191/2097152:ℚ), (-1448097/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-665/131072:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw58,pw45] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half true false

private def pw59 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (6493943/16777216:ℚ) (2221571785896,2221571785921) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16979703/16777216:ℚ) (10191965888662,10191965888666) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16574729/16777216:ℚ) (9809384642510,9809384642515) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw59,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw64 := cornerPower qLo qHi (10830111/33554432:ℚ) (1665704646619,1665704646642) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31801631/33554432:ℚ) (9184797488414,9184797488423) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (31112929/33554432:ℚ) (8871539188924,8871539188934) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (6635807/33554432:ℚ) (766327487681,766327487697) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (14426737/33554432:ℚ) (2624107545872,2624107545899) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (31203953/33554432:ℚ) (8912711409885,8912711409894) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (31710607/33554432:ℚ) (9143165109092,9143165109100) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (10232433/33554432:ℚ) (1522377422826,1522377422848) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw63,pw59,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw72.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(2581935/16777216:ℚ), (294403/1048576:ℚ), (-1337319/2097152:ℚ)]

private def mixed_00100100 : ℚ := (23165/262144:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 0 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw75,pw58,pw76] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half true true

private def box_001001010 : RayRectangle := box_00100101.half false false

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half false true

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
  adaptiveCornerCheck_split box_00100101 false check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw77 := cornerPower qLo qHi (18077643/33554432:ℚ) (3752029603879,3752029603907) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (30660555/33554432:ℚ) (8667966208558,8667966208569) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32254005/33554432:ℚ) (9392736718764,9392736718771) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (13883339/33554432:ℚ) (2469185227156,2469185227182) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw63,pw3,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (19883721/33554432:ℚ) (4363286554439,4363286554467) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (28272329/33554432:ℚ) (7622498106076,7622498106093) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (30447927/33554432:ℚ) (8572885150128,8572885150140) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (11495113/33554432:ℚ) (1830700756278,1830700756302) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw81,pw82,pw83,pw84]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw73.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(1320019/16777216:ℚ), (200389/1048576:ℚ), (-429649/524288:ℚ)]

private def mixed_0010011 : ℚ := (-13713/131072:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw47,pw47,pw74] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def pw86 := cornerPower qLo qHi (11784569/16777216:ℚ) (5712904151846,5712904151870) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (13381255/16777216:ℚ) (6987473126111,6987473126131) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3395961/16777216:ℚ) (795098346742,795098346759) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw86,pw87,pw88]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00101 : Fin 3 → ℚ := ![(486941/8388608:ℚ), (101469/524288:ℚ), (-3374015/4194304:ℚ)]

private def mixed_00101 : ℚ := (-302865/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt5 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw29,pw29,pw90] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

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

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private def box_00110010000 : RayRectangle := box_0011001000.half true false

private theorem check_00110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010000 :=
  adaptiveCornerCheck_omitted (r:=box_00110010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(6548922897766,6548922897788),
    (8243344026051,8243344026083),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010001 : RayRectangle := box_0011001000.half true true

private theorem check_00110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010001 :=
  adaptiveCornerCheck_omitted (r:=box_00110010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_split box_0011001000 true check_00110010000 check_00110010001

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half true false

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_omitted (r:=box_00110010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010101 : RayRectangle := box_0011001010.half true true

private def box_001100101010 : RayRectangle := box_00110010101.half false false

private def pw91 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw92 := cornerPower qLo qHi (31072713/33554432:ℚ) (8853370997664,8853370997674) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (33169865/33554432:ℚ) (9818957501698,9818957501702) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33938999/33554432:ℚ) (10182260349012,10182260349017) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw91,![pw92,pw93,pw94,pw92]⟩

private def pw95 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw95,pw95,pw96,pw95]⟩

private def pw97 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31290283/33554432:ℚ) (8951825399120,8951825399130) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (32863147/33554432:ℚ) (9675440860611,9675440860616) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (33721429/33554432:ℚ) (10078996719423,10078996719426) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (30765995/33554432:ℚ) (8715259330597,8715259330608) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw97,pw91,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (8299895/8388608:ℚ) (9832902875701,9832902875705) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (8168823/8388608:ℚ) (9587927153630,9587927153635) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8477321/8388608:ℚ) (10168134041609,10168134041613) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw97,pw0,![pw102,pw103,pw104,pw103]⟩

private def pw105 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw106.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101010 : Fin 3 → ℚ := ![(6988173/16777216:ℚ), (148839/262144:ℚ), (-649317/524288:ℚ)]

private def mixed_001100101010 : ℚ := (-6951/16384:ℚ)

private def form_001100101010 : CornerBilinear := cornerBilinearOf 0 shift_001100101010 mixed_001100101010

private theorem check_001100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101010) (cross:=mixed_001100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101010) (ps:=profiles) box_001100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw58,pw75,pw58] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_001100101011 : RayRectangle := box_00110010101.half false true

private theorem check_001100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101011 :=
  adaptiveCornerCheck_omitted (r:=box_001100101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9440428223900,9440428223913),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_split box_00110010101 false check_001100101010 check_001100101011

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 true check_00110010100 check_00110010101

private def box_0011001011 : RayRectangle := box_001100101.half false true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 false check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw108 := cornerPower qLo qHi (25920263/33554432:ℚ) (6642156145463,6642156145484) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (30114567/33554432:ℚ) (8424596918206,8424596918219) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32799993/33554432:ℚ) (9645987338879,9645987338885) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (21725959/33554432:ℚ) (5021172542122,5021172542148) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw63,pw35,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (9671965/16777216:ℚ) (4177041212787,4177041212815) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw112,pw112,pw113,pw114]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011010 : Fin 3 → ℚ := ![(1829025/16777216:ℚ), (75867/524288:ℚ), (-3691695/4194304:ℚ)]

private def mixed_0011010 : ℚ := (-6197/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt21 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw29,pw58,pw116] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half false false

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_omitted (r:=box_00110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (7142184228789,7142184228836),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110111 : RayRectangle := box_0011011.half false true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (6666666666663,6666666666715),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw117 := cornerPower qLo qHi (35282815/33554432:ℚ) (10828625132595,10828625132604) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (26894207/33554432:ℚ) (7042050468220,7042050468239) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31826049/33554432:ℚ) (9195977616570,9195977616578) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw117,pw118,pw119,pw118]⟩

private def pw120 := cornerPower qLo qHi (38956741/33554432:ℚ) (12669440613722,12669440613746) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (22179525/33554432:ℚ) (5188328504279,5188328504305) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (28152123/33554432:ℚ) (7571195413925,7571195413942) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw120,pw121,pw122,pw121]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_00111 : Fin 3 → ℚ := ![(1201865/16777216:ℚ), (124349/1048576:ℚ), (-6976013/8388608:ℚ)]

private def mixed_00111 : ℚ := (11491/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt23 pt16 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw115,pw47,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw124 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw124,pw125,pw124,pw126]⟩

private def pw127 := cornerPower qLo qHi (16142851/33554432:ℚ) (3135790322651,3135790322678) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (17411581/33554432:ℚ) (3535295046859,3535295046886) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw127,pw127,pw128,pw128]⟩

private def gap15Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw130 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (1283987/8388608:ℚ), (-11401851/16777216:ℚ)]

private def mixed_010 : ℚ := (-844527/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw47,pw15,pw130] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw131 := cornerPower qLo qHi (6267291/16777216:ℚ) (2099938517018,2099938517044) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (10461595/16777216:ℚ) (4730307062473,4730307062500) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (10509925/16777216:ℚ) (4764989791426,4764989791453) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (6315621/16777216:ℚ) (2125662599689,2125662599714) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (1704843/2097152:ℚ) (7201777945761,7201777945780) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1180555/2097152:ℚ) (4022375571833,4022375571860) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1440885/2097152:ℚ) (5516329244615,5516329244640) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (131979/2097152:ℚ) (124813567484,124813567491) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw135,pw136,pw137,pw138]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw73.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(373141/8388608:ℚ), (21811/131072:ℚ), (-820787/1048576:ℚ)]

private def mixed_01100 : ℚ := (-105999/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt16 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw139,pw17,pw76] (by decide +kernel) (gx:=gap16Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw140 := cornerPower qLo qHi (2670575/2097152:ℚ) (14668348942795,14668348942836) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1097711/2097152:ℚ) (3584269384405,3584269384432) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1523729/2097152:ℚ) (6027407490340,6027407490364) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw140,pw141,pw142,pw141]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(1307199/16777216:ℚ), (550063/4194304:ℚ), (-7127213/8388608:ℚ)]

private def mixed_01101 : ℚ := (-64109/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw89,pw115,pw143] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw144 := cornerPower qLo qHi (23311131/16777216:ℚ) (16842304316326,16842304316388) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (6533915/16777216:ℚ) (2243284156557,2243284156582) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (10243301/16777216:ℚ) (4574823009254,4574823009281) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw144,pw145,pw146,pw145]⟩

private def gap17Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (586035/4194304:ℚ), (-13702195/16777216:ℚ)]

private def mixed_0111 : ℚ := (-284793/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw30,pw15,pw148] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw149 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw150 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw149,pw149,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw151,pw152,pw152,pw152]⟩

private def gap19Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-515807/16777216:ℚ), (1303657/16777216:ℚ), (-12552023/16777216:ℚ)]

private def mixed_1 : ℚ := (-1705669/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw116,pw30,pw154] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10011011Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001100Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (5230655/16777216:ℚ) (1576700939095,1576700939118) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19935169/16777216:ℚ) (13143581795466,13143581795494) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13619263/16777216:ℚ) (7185480705106,7185480705125) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4017679/33554432:ℚ) (345956691549,345956691560) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (29536753/33554432:ℚ) (8169838273452,8169838273466) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (20794895/33554432:ℚ) (4684417921704,4684417921731) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(405363/16777216:ℚ), (2277707/8388608:ℚ), (-5557293/8388608:ℚ)]

private def mixed_0000 : ℚ := (166365/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (921057/16777216:ℚ) (100521820367,100521820373) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17698273/16777216:ℚ) (10884000550071,10884000550081) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15856159/16777216:ℚ) (9143947039067,9143947039075) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (4175531/16777216:ℚ) (1103239185187,1103239185207) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12564139/16777216:ℚ) (6323376709813,6323376709836) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12601685/16777216:ℚ) (6353353025688,6353353025711) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4213077/16777216:ℚ) (1119003674312,1119003674331) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(958603/8388608:ℚ), (469915/2097152:ℚ), (-2022725/4194304:ℚ)]

private def mixed_0001 : ℚ := (-65317/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw31 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (1709079/16777216:ℚ) (267783708162,267783708171) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17437719/16777216:ℚ) (10631131029128,10631131029136) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16116713/16777216:ℚ) (9383240062916,9383240062923) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw36 := cornerPower qLo qHi (840493/8388608:ℚ) (260840801156,260840801165) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (8180525/8388608:ℚ) (9609705565850,9609705565856) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7548115/8388608:ℚ) (8459160460111,8459160460123) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (208083/8388608:ℚ) (28537552492,28537552496) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (4909873/33554432:ℚ) (475405368564,475405368577) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32172849/33554432:ℚ) (9355305989650,9355305989657) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (30741711/33554432:ℚ) (8704358783852,8704358783863) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (715569/33554432:ℚ) (22458034381,22458034385) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(1388119/8388608:ℚ), (288647/1048576:ℚ), (-75581/262144:ℚ)]

private def mixed_001000000 : ℚ := (28143/131072:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw29,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw48 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw49 := cornerPower qLo qHi (5069681/33554432:ℚ) (500162933405,500162933418) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34429809/33554432:ℚ) (10416633033649,10416633033654) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32679055/33554432:ℚ) (9589677294820,9589677294825) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw48,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (6558313/33554432:ℚ) (752191720655,752191720671) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (31724137/33554432:ℚ) (9149349016606,9149349016614) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (31190423/33554432:ℚ) (8906587032647,8906587032657) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2364009/33554432:ℚ) (149266891559,149266891566) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw48,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(3052197/16777216:ℚ), (301177/1048576:ℚ), (-578283/1048576:ℚ)]

private def mixed_001000001 : ℚ := (3083/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw58,pw46] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw59 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw60 := cornerPower qLo qHi (2493083/16777216:ℚ) (487166865662,487166865675) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15075995/16777216:ℚ) (8441196146312,8441196146324) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (14284133/16777216:ℚ) (7749344945603,7749344945619) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1701221/16777216:ℚ) (265834903824,265834903833) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw19,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (4163091/16777216:ℚ) (1098034210972,1098034210992) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (14648851/16777216:ℚ) (8065286874465,8065286874480) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (14711277/16777216:ℚ) (8119830174414,8119830174428) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31213/16777216:ℚ) (470373816,470373819) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw48,![pw64,pw65,pw66,pw67]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1022943/8388608:ℚ), (236479/1048576:ℚ), (-1052457/1048576:ℚ)]

private def mixed_00100001 : ℚ := (-143675/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw58,pw69,pw47] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw70 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw71 := cornerPower qLo qHi (2931069/16777216:ℚ) (629627451559,629627451573) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16562557/16777216:ℚ) (9797969457316,9797969457321) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15943299/16777216:ℚ) (9223722485349,9223722485357) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1882493/16777216:ℚ) (312109494397,312109494407) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw48,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (4664799/16777216:ℚ) (1315043178392,1315043178413) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (16199135/16777216:ℚ) (9459410624324,9459410624330) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (16306721/16777216:ℚ) (9559178111679,9559178111685) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3616223/16777216:ℚ) (878371943543,878371943561) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw13,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (5029145/16777216:ℚ) (1481517633414,1481517633436) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (15514905/16777216:ℚ) (8834004071829,8834004071840) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (15942375/16777216:ℚ) (9222875235231,9222875235239) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2931993/16777216:ℚ) (629942073216,629942073231) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw79,pw80,pw81,pw82]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw44.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000101 : Fin 3 → ℚ := ![(1106917/4194304:ℚ), (192459/524288:ℚ), (-1858063/2097152:ℚ)]

private def mixed_001000101 : ℚ := (-32517/131072:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw58,pw58,pw57] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw83 := cornerPower qLo qHi (5868443/16777216:ℚ) (1892103345829,1892103345853) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14257051/16777216:ℚ) (7726071007565,7726071007582) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (15103077/16777216:ℚ) (8465242309811,8465242309823) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1674139/16777216:ℚ) (259158852411,259158852421) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100011 : Fin 3 → ℚ := ![(359443/8388608:ℚ), (120005/1048576:ℚ), (-388957/1048576:ℚ)]

private def mixed_00100011 : ℚ := (89273/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw29,pw29,pw88] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half true false

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100101 : RayRectangle := box_0010010.half true true

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw89 := cornerPower qLo qHi (8694313/16777216:ℚ) (3527910629764,3527910629792) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14985769/16777216:ℚ) (8361266626365,8361266626378) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16471511/16777216:ℚ) (9712740101772,9712740101777) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (6597161/16777216:ℚ) (2277797658559,2277797658585) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (9585235/16777216:ℚ) (4117830480865,4117830480892) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (13779539/16777216:ℚ) (7319967478539,7319967478557) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15580589/16777216:ℚ) (8893354543801,8893354543811) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (5390931/16777216:ℚ) (1653958219692,1653958219715) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw68.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(1510913/8388608:ℚ), (130451/524288:ℚ), (-241173/262144:ℚ)]

private def mixed_0010011 : ℚ := (-6453/32768:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw69,pw58,pw98] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw99 := cornerPower qLo qHi (15454673/33554432:ℚ) (2926569639018,2926569639046) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (23843281/33554432:ℚ) (5818581518852,5818581518876) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (26488367/33554432:ℚ) (6874367427801,6874367427822) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1322543/33554432:ℚ) (59452978704,59452978709) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw99,pw100,pw101,pw102]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001010 : Fin 3 → ℚ := ![(848181/8388608:ℚ), (25919/131072:ℚ), (-3615089/4194304:ℚ)]

private def mixed_001010 : ℚ := (-352891/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt16 pt5 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw104,pw104,pw105] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw106 := cornerPower qLo qHi (22628681/33554432:ℚ) (5355841711700,5355841711725) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (27702967/33554432:ℚ) (7380634583555,7380634583573) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (5851465/33554432:ℚ) (627811510570,627811510585) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw106,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(541825/16777216:ℚ), (216941/4194304:ℚ), (-307569/524288:ℚ)]

private def mixed_001011 : ℚ := (32447/131072:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw44,pw69,pw110] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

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

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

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

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def pw111 := cornerPower qLo qHi (24226959/33554432:ℚ) (5967679480998,5967679481022) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (32615567/33554432:ℚ) (9560165322983,9560165322989) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (34493297/33554432:ℚ) (10447093566370,10447093566376) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw59,![pw111,pw112,pw113,pw111]⟩

private def pw114 := cornerPower qLo qHi (1746829/2097152:ℚ) (7484907615343,7484907615361) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2008973/2097152:ℚ) (9341814567343,9341814567350) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2185331/2097152:ℚ) (10674578307864,10674578307871) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw114,pw115,pw116,pw114]⟩

private def pw117 := cornerPower qLo qHi (6273849/8388608:ℚ) (6310266873661,6310266873684) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7846713/8388608:ℚ) (8995653284359,8995653284368) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (8406215/8388608:ℚ) (10033287479132,10033287479135) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5749561/8388608:ℚ) (5495138429260,5495138429285) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw70,pw59,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (14414409/16777216:ℚ) (7861663113499,7861663113515) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15462985/16777216:ℚ) (8787194284602,8787194284613) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (17042871/16777216:ℚ) (10252127026609,10252127026614) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (13365833/16777216:ℚ) (6974713541064,6974713541084) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw70,pw35,![pw121,pw122,pw123,pw124]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw69.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw15.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100100 : Fin 3 → ℚ := ![(2056327/16777216:ℚ), (246841/1048576:ℚ), (-1803025/2097152:ℚ)]

private def mixed_001100100 : ℚ := (-11117/131072:ℚ)

private def form_001100100 : CornerBilinear := cornerBilinearOf 0 shift_001100100 mixed_001100100

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100100) (cross:=mixed_001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100100) (ps:=profiles) box_001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw58,pw18,pw125] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001100101 : RayRectangle := box_00110010.half true true

private def pw126 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw126,pw126,pw127,pw126]⟩

private def pw128 := cornerPower qLo qHi (16303843/16777216:ℚ) (9556504235609,9556504235615) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (15255267/16777216:ℚ) (8600840967394,8600840967406) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (17250589/16777216:ℚ) (10450877034811,10450877034817) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw128,pw129,pw130,pw129]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101 : Fin 3 → ℚ := ![(2378187/8388608:ℚ), (101409/262144:ℚ), (-1094373/1048576:ℚ)]

private def mixed_001100101 : ℚ := (-16901/65536:ℚ)

private def form_001100101 : CornerBilinear := cornerBilinearOf 0 shift_001100101 mixed_001100101

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101) (cross:=mixed_001100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101) (ps:=profiles) box_001100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw29,pw18,pw29] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (7596218781107,7596218781148),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def box_00110100 : RayRectangle := box_0011010.half false false

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_omitted (r:=box_00110100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(3009222285514,3009222285541),
    (5064145854069,5064145854135),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110101 : RayRectangle := box_0011010.half false true

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_omitted (r:=box_00110101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2398568731244,2398568731270),
    (4444444444440,4444444444509),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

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

private def pw131 := cornerPower qLo qHi (6653755/8388608:ℚ) (6926537154193,6926537154214) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (8026309/8388608:ℚ) (9324163697956,9324163697964) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (4556603/8388608:ℚ) (3801086354131,3801086354158) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw131,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw135 := cornerPower qLo qHi (5187161/8388608:ℚ) (4667915171602,4667915171629) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6235737/8388608:ℚ) (6249618183284,6249618183306) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (7395751/8388608:ℚ) (8190123956755,8190123956769) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2041433/8388608:ℚ) (1064686398472,1064686398491) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw134,pw3,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (7118723/8388608:ℚ) (7709238838237,7709238838253) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (6070147/8388608:ℚ) (5988630554371,5988630554394) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (7561341/8388608:ℚ) (8482665377369,8482665377381) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3972995/8388608:ℚ) (3058903233733,3058903233761) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw134,pw59,![pw139,pw140,pw141,pw142]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw30.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0011100 : Fin 3 → ℚ := ![(3203589/8388608:ℚ), (541187/1048576:ℚ), (-2470217/2097152:ℚ)]

private def mixed_0011100 : ℚ := (-140849/262144:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw125,pw29,pw143] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def pw144 := cornerPower qLo qHi (36057303/33554432:ℚ) (11207778378871,11207778378882) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (23474391/33554432:ℚ) (5676547282025,5676547282050) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31051561/33554432:ℚ) (8843820776379,8843820776389) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw134,pw0,![pw144,pw145,pw146,pw145]⟩

private def pw147 := cornerPower qLo qHi (37983135/33554432:ℚ) (12171268189357,12171268189376) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (21205919/33554432:ℚ) (4832016357520,4832016357546) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (29125729/33554432:ℚ) (7990380519010,7990380519025) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw147,pw148,pw149,pw148]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(2166021/16777216:ℚ), (131455/1048576:ℚ), (-3574513/4194304:ℚ)]

private def mixed_001111 : ℚ := (-45795/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt20 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw15,pw69,pw151] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw152 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw152,pw153,pw152,pw154]⟩

private def pw155 := cornerPower qLo qHi (15509679/33554432:ℚ) (2943096095302,2943096095329) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (18044753/33554432:ℚ) (3741215859641,3741215859669) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw155,pw155,pw156,pw156]⟩

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw158 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (1229991/8388608:ℚ), (-10768679/16777216:ℚ)]

private def mixed_010 : ℚ := (-898523/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw29,pw157,pw158] (by decide +kernel) (gx:=gap1Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw159 := cornerPower qLo qHi (11862455/33554432:ℚ) (1924287955870,1924287955894) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (20251063/33554432:ℚ) (4491738325328,4491738325355) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (21691977/33554432:ℚ) (5008730394522,5008730394548) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13303369/33554432:ℚ) (2307707087586,2307707087612) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (6623237/8388608:ℚ) (6876251852579,6876251852600) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4526085/8388608:ℚ) (3760815648652,3760815648680) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (5959675/8388608:ℚ) (5816809754403,5816809754427) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (331781/8388608:ℚ) (59779703915,59779703920) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw163,pw164,pw165,pw166]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw68.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(175421/2097152:ℚ), (682911/4194304:ℚ), (-6594759/8388608:ℚ)]

private def mixed_01100 : ℚ := (-176437/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt20 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw15,pw125,pw98] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw167 := cornerPower qLo qHi (41913789/33554432:ℚ) (14227170025718,14227170025755) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16747965/33554432:ℚ) (3324126781876,3324126781904) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (25195075/33554432:ℚ) (6350039136788,6350039136811) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw167,pw168,pw169,pw168]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(1907229/16777216:ℚ), (49553/524288:ℚ), (-1774655/2097152:ℚ)]

private def mixed_01101 : ℚ := (-66387/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw109,pw44,pw171] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw172 := cornerPower qLo qHi (5746169/4194304:ℚ) (16470003071613,16470003071671) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1551865/4194304:ℚ) (2068253347600,2068253347625) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2642439/4194304:ℚ) (4808055297959,4808055297985) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw172,pw173,pw174,pw173]⟩

private def gap22Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (68385/524288:ℚ), (-13682457/16777216:ℚ)]

private def mixed_0111 : ℚ := (-408339/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw30,pw157,pw143] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw175 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw176 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw175,pw175,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw177,pw178,pw178,pw178]⟩

private def gap24Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-23669/2097152:ℚ), (488601/8388608:ℚ), (-382049/524288:ℚ)]

private def mixed_1 : ℚ := (-3737793/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw171,pw171,pw180] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox1001100Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10011010Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (4642705/16777216:ℚ) (1305184970235,1305184970256) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20523119/16777216:ℚ) (13763263156739,13763263156772) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13031313/16777216:ℚ) (6700069985984,6700069986006) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4348813/8388608:ℚ) (3530041569308,3530041569336) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8234099/8388608:ℚ) (9709643943136,9709643943141) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8543117/8388608:ℚ) (10293501501110,10293501501115) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1593733/16777216:ℚ) (239709900469,239709900478) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15183483/16777216:ℚ) (8536783577449,8536783577462) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9982341/16777216:ℚ) (4391478661404,4391478661431) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(4761/4194304:ℚ), (662689/2097152:ℚ), (-2729543/4194304:ℚ)]

private def mixed_0000 : ℚ := (90023/1048576:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (2901133/33554432:ℚ) (206488561316,206488561325) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (36455565/33554432:ℚ) (11404618112249,11404618112262) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (30653299/33554432:ℚ) (8664715160417,8664715160429) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (9247217/33554432:ℚ) (1296686306293,1296686306314) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (26024433/33554432:ℚ) (6684514710373,6684514710394) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24307215/33554432:ℚ) (5999042905533,5999042905557) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7529999/33554432:ℚ) (936333804499,936333804517) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(1183915/16777216:ℚ), (510631/2097152:ℚ), (-4294215/8388608:ℚ)]

private def mixed_0001 : ℚ := (-62035/1048576:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (1555043/8388608:ℚ) (691656820205,691656820220) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8895075/8388608:ℚ) (10973690112398,10973690112408) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (7882141/8388608:ℚ) (9060112251501,9060112251510) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (93397/524288:ℚ) (649362888709,649362888724) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (486613/524288:ℚ) (8885238110418,8885238110428) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (430891/524288:ℚ) (7327523859105,7327523859123) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (37675/524288:ℚ) (154017113661,154017113668) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (9302157/33554432:ℚ) (1308917952872,1308917952893) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (30273677/33554432:ℚ) (8495254552529,8495254552541) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28446579/33554432:ℚ) (7697092986959,7697092986976) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (913549/33554432:ℚ) (33075398520,33075398524) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1570983/16777216:ℚ), (1118029/4194304:ℚ), (-1244727/2097152:ℚ)]

private def mixed_0010000 : ℚ := (-2855/262144:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw49 := cornerPower qLo qHi (9692825/33554432:ℚ) (1397109624496,1397109624517) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34858649/33554432:ℚ) (10623020625582,10623020625589) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32250215/33554432:ℚ) (9390987469196,9390987469202) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (12787117/33554432:ℚ) (2167388505685,2167388505711) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (29564333/33554432:ℚ) (8181932623606,8181932623620) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (29155923/33554432:ℚ) (8003513458488,8003513458503) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4398509/33554432:ℚ) (399354613990,399354614001) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1750985/16777216:ℚ), (562313/2097152:ℚ), (-1424729/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-12307/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw47,pw59] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half true false

private def pw60 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw61 := cornerPower qLo qHi (3313109/8388608:ℚ) (2293719254318,2293719254343) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8555989/8388608:ℚ) (10318094025198,10318094025203) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8221227/8388608:ℚ) (9685597348354,9685597348360) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw60,![pw61,pw62,pw63,pw61]⟩

private def pw64 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw65 := cornerPower qLo qHi (11092889/33554432:ℚ) (1730215688295,1730215688319) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32064409/33554432:ℚ) (9305377499997,9305377500005) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (30850151/33554432:ℚ) (8753074026214,8753074026224) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (6898585/33554432:ℚ) (814979744205,814979744221) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw13,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (14632703/33554432:ℚ) (2683733341123,2683733341150) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (31409919/33554432:ℚ) (9006133938480,9006133938489) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (31504641/33554432:ℚ) (9049218747002,9049218747011) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (10438399/33554432:ℚ) (1571231435292,1571231435315) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw64,pw60,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw73.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw74.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw76 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(2686349/16777216:ℚ), (328747/1048576:ℚ), (-1304083/2097152:ℚ)]

private def mixed_00100100 : ℚ := (19797/262144:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 0 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw58,pw76,pw57] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half true true

private def box_001001010 : RayRectangle := box_00100101.half false false

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half false true

private def pw77 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw78 := cornerPower qLo qHi (1722605/4194304:ℚ) (2440354301258,2440354301284) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4081901/4194304:ℚ) (9578588239894,9578588239900) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (4044563/4194304:ℚ) (9440090037079,9440090037085) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1460461/4194304:ℚ) (1878528660155,1878528660179) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw77,pw60,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (4428009/8388608:ℚ) (3632472857605,3632472857633) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8098025/8388608:ℚ) (9456555518424,9456555518430) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8154903/8388608:ℚ) (9562044612712,9562044612718) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (3903721/8388608:ℚ) (2974800307566,2974800307593) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw77,pw3,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (4557245/8388608:ℚ) (3801935218804,3801935218832) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (7702973/8388608:ℚ) (8735875218965,8735875218976) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8025667/8388608:ℚ) (9322981642442,9322981642449) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3508669/8388608:ℚ) (2511981328478,2511981328504) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw64,pw3,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw73.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw91.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001001011 : Fin 3 → ℚ := ![(-1632417/2097152:ℚ), (-202011/262144:ℚ), (3189741/2097152:ℚ)]

private def mixed_001001011 : ℚ := (334919/131072:ℚ)

private def form_001001011 : CornerBilinear := cornerBilinearOf 0 shift_001001011 mixed_001001011

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001011) (cross:=mixed_001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001011) (ps:=profiles) box_001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw76,pw76,pw93] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 false check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw94 := cornerPower qLo qHi (19982637/33554432:ℚ) (4397739997091,4397739997119) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (28371245/33554432:ℚ) (7664810271141,7664810271158) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (30349011/33554432:ℚ) (8528784826919,8528784826931) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (11594029/33554432:ℚ) (1855731861466,1855731861490) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw94,pw95,pw96,pw97]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw74.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010011 : Fin 3 → ℚ := ![(1376825/16777216:ℚ), (462353/2097152:ℚ), (-1678895/2097152:ℚ)]

private def mixed_0010011 : ℚ := (-59429/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt10 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw47,pw47,pw75] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def pw98 := cornerPower qLo qHi (11784569/16777216:ℚ) (5712904151846,5712904151870) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (13381255/16777216:ℚ) (6987473126111,6987473126131) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3395961/16777216:ℚ) (795098346742,795098346759) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw98,pw98,pw99,pw100]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00101 : Fin 3 → ℚ := ![(990381/16777216:ℚ), (924495/4194304:ℚ), (-6566697/8388608:ℚ)]

private def mixed_00101 : ℚ := (-79173/524288:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt17 pt5 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw29,pw101,pw91] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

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

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_omitted (r:=box_0011001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6977617654195,6977617654214),
    (8243344026051,8243344026083),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half true false

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_omitted (r:=box_00110010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010101 : RayRectangle := box_0011001010.half true true

private def box_001100101010 : RayRectangle := box_00110010101.half false false

private def pw102 := cornerPower qLo qHi (31096509/33554432:ℚ) (8864119543102,8864119543112) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (33193661/33554432:ℚ) (9830124481628,9830124481632) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (33915203/33554432:ℚ) (10170947316343,10170947316347) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw77,![pw102,pw103,pw104,pw102]⟩

private def pw105 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw105,pw105,pw106,pw105]⟩

private def pw107 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15654047/16777216:ℚ) (8959902987139,8959902987149) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16440479/16777216:ℚ) (9683753477038,9683753477043) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16851809/16777216:ℚ) (10070560428893,10070560428897) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (15391903/16777216:ℚ) (8723257492081,8723257492092) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw107,pw77,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (8298423/8388608:ℚ) (9830139032354,9830139032358) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8167351/8388608:ℚ) (9585188928506,9585188928511) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8478793/8388608:ℚ) (10170932581431,10170932581435) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw112,pw113,pw114,pw113]⟩

private def pw115 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw116.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101010 : Fin 3 → ℚ := ![(7083597/16777216:ℚ), (156279/262144:ℚ), (-640523/524288:ℚ)]

private def mixed_001100101010 : ℚ := (-881/2048:ℚ)

private def form_001100101010 : CornerBilinear := cornerBilinearOf 0 shift_001100101010 mixed_001100101010

private theorem check_001100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101010) (cross:=mixed_001100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101010) (ps:=profiles) box_001100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw76,pw18,pw76] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_001100101011 : RayRectangle := box_00110010101.half false true

private theorem check_001100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101011 :=
  adaptiveCornerCheck_omitted (r:=box_001100101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9440428223900,9440428223913),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_split box_00110010101 false check_001100101010 check_001100101011

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 true check_00110010100 check_00110010101

private def box_0011001011 : RayRectangle := box_001100101.half false true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 false check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw117 := cornerPower qLo qHi (25969087/33554432:ℚ) (6661997035988,6661997036009) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (30163391/33554432:ℚ) (8446255534159,8446255534172) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32751169/33554432:ℚ) (9623239710410,9623239710416) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (21774783/33554432:ℚ) (5039068865148,5039068865174) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw64,pw35,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (27626689/33554432:ℚ) (7348450904727,7348450904745) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31093567/33554432:ℚ) (8862790394282,8862790394292) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (19238081/33554432:ℚ) (4140872450182,4140872450210) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw121,pw121,pw122,pw123]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011010 : Fin 3 → ℚ := ![(408081/16777216:ℚ), (151385/2097152:ℚ), (-1436709/2097152:ℚ)]

private def mixed_0011010 : ℚ := (96055/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt23 pt17 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw29,pw76,pw125] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half false false

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_omitted (r:=box_00110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (7142184228789,7142184228836),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110111 : RayRectangle := box_0011011.half false true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (6666666666663,6666666666715),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw126 := cornerPower qLo qHi (35282815/33554432:ℚ) (10828625132595,10828625132604) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (26894207/33554432:ℚ) (7042050468220,7042050468239) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31826049/33554432:ℚ) (9195977616570,9195977616578) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw126,pw127,pw128,pw127]⟩

private def pw129 := cornerPower qLo qHi (38956741/33554432:ℚ) (12669440613722,12669440613746) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (22179525/33554432:ℚ) (5188328504279,5188328504305) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (28152123/33554432:ℚ) (7571195413925,7571195413942) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw129,pw130,pw131,pw130]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00111 : Fin 3 → ℚ := ![(1597529/16777216:ℚ), (173807/1048576:ℚ), (-7173845/8388608:ℚ)]

private def mixed_00111 : ℚ := (-87425/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt18 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw73,pw47,pw133] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw134 := cornerPower qLo qHi (178691/524288:ℚ) (1815858305998,1815858306022) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (345597/524288:ℚ) (5165612932472,5165612932498) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (702979/524288:ℚ) (15917707922526,15917707922578) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw134,pw135,pw134,pw136]⟩

private def pw137 := cornerPower qLo qHi (16142851/33554432:ℚ) (3135790322651,3135790322678) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (17411581/33554432:ℚ) (3535295046859,3535295046886) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw137,pw137,pw138,pw138]⟩

private def gap17Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (746487/4194304:ℚ), (-10801859/16777216:ℚ)]

private def mixed_010 : ℚ := (-468303/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw76,pw44,pw140] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw141 := cornerPower qLo qHi (3158631/8388608:ℚ) (2126538064805,2126538064830) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (5255783/8388608:ℚ) (4766169051955,4766169051982) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (5229977/8388608:ℚ) (4729131084798,4729131084825) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3132825/8388608:ℚ) (2099067110047,2099067110072) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (1704843/2097152:ℚ) (7201777945761,7201777945780) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1180555/2097152:ℚ) (4022375571833,4022375571860) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1440885/2097152:ℚ) (5516329244615,5516329244640) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (131979/2097152:ℚ) (124813567484,124813567491) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw145,pw146,pw147,pw148]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw74.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(755385/16777216:ℚ), (806997/4194304:ℚ), (-6575399/8388608:ℚ)]

private def mixed_01100 : ℚ := (-321043/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw17,pw133,pw91] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw149 := cornerPower qLo qHi (2670575/2097152:ℚ) (14668348942795,14668348942836) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1097711/2097152:ℚ) (3584269384405,3584269384432) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (1523729/2097152:ℚ) (6027407490340,6027407490364) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw149,pw150,pw151,pw150]⟩

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw153 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(1307199/16777216:ℚ), (550063/4194304:ℚ), (-7127213/8388608:ℚ)]

private def mixed_01101 : ℚ := (-64109/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt26 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw15,pw124,pw153] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw154 := cornerPower qLo qHi (23311131/16777216:ℚ) (16842304316326,16842304316388) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6533915/16777216:ℚ) (2243284156557,2243284156582) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (10243301/16777216:ℚ) (4574823009254,4574823009281) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw154,pw155,pw156,pw155]⟩

private def gap19Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (685977/4194304:ℚ), (-13702195/16777216:ℚ)]

private def mixed_0111 : ℚ := (-384735/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw125,pw44,pw139] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw158 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw159 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw158,pw158,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw160,pw161,pw161,pw161]⟩

private def gap21Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-815803/16777216:ℚ), (1603653/16777216:ℚ), (-12252027/16777216:ℚ)]

private def mixed_1 : ℚ := (-1855667/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw153,pw30,pw163] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10011010Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10010101Ray0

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (21470379/33554432:ℚ) (4927874453654,4927874453680) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (45638485/33554432:ℚ) (16282511560178,16282511560235) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw4 := cornerPower qLo qHi (511371/4194304:ℚ) (356012325485,356012325496) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4705675/4194304:ℚ) (12000184831371,12000184831389) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3682933/4194304:ℚ) (8137731763960,8137731763974) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw8 := cornerPower qLo qHi (15636413/33554432:ℚ) (2981303655187,2981303655214) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34695235/33554432:ℚ) (10544198261203,10544198261210) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (32413629/33554432:ℚ) (9466519229594,9466519229600) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (10002779/33554432:ℚ) (1468579292810,1468579292832) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26779995/33554432:ℚ) (6994710165059,6994710165079) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (23551653/33554432:ℚ) (5706188261238,5706188261262) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (6774437/33554432:ℚ) (791856551777,791856551794) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000 : Fin 3 → ℚ := ![(431313/8388608:ℚ), (2476797/8388608:ℚ), (-8939821/16777216:ℚ)]

private def mixed_000 : ℚ := (-77845/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 0 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw21 := cornerPower qLo qHi (10766941/33554432:ℚ) (1650331852044,1650331852067) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (35932765/33554432:ℚ) (11146485782539,11146485782550) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (31176099/33554432:ℚ) (8900104943296,8900104943306) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (16920173/33554432:ℚ) (3378463091011,3378463091038) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25308781/33554432:ℚ) (6395520727224,6395520727246) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (25022867/33554432:ℚ) (6281385560255,6281385560277) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (142957/33554432:ℚ) (1748944045,1748944048) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap2Cap : ℚ := 4*(pw28.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw28 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100 : Fin 3 → ℚ := ![(431313/8388608:ℚ), (2476797/8388608:ℚ), (-2964511/4194304:ℚ)]

private def mixed_00100 : ℚ := (-241421/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw33 := cornerPower qLo qHi (8898025/16777216:ℚ) (3659819640676,3659819640704) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (17286633/16777216:ℚ) (10485508114444,10485508114451) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16267799/16777216:ℚ) (9523040066252,9523040066258) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw37 := cornerPower qLo qHi (13617767/33554432:ℚ) (2394743252755,2394743252781) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (30394983/33554432:ℚ) (8549270362977,8549270362989) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (28325273/33554432:ℚ) (7645134603181,7645134603198) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (5229159/33554432:ℚ) (525328755294,525328755307) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw36,pw15,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (10336549/16777216:ℚ) (4641005975109,4641005975136) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14530853/16777216:ℚ) (7962559932727,7962559932742) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (14829275/16777216:ℚ) (8223298336450,8223298336463) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (6142245/16777216:ℚ) (2033919869816,2033919869840) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw36,pw7,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(217621/2097152:ℚ), (342425/1048576:ℚ), (-2939693/4194304:ℚ)]

private def mixed_001010 : ℚ := (-13111/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw48,pw49,pw29] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

private def pw50 := cornerPower qLo qHi (24040905/33554432:ℚ) (5895204691909,5895204691933) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (26290743/33554432:ℚ) (6793255163852,6793255163872) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (7263689/33554432:ℚ) (884393559050,884393559068) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw50,pw50,pw51,pw52]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(503765/16777216:ℚ), (957299/4194304:ℚ), (-1528615/2097152:ℚ)]

private def mixed_001011 : ℚ := (-65401/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw54] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half true false

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_omitted (r:=box_00110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110001 : RayRectangle := box_0011000.half true true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 true check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def pw55 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (19031107/33554432:ℚ) (4070485183336,4070485183364) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (31614019/33554432:ℚ) (9099064261718,9099064261727) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31300541/33554432:ℚ) (8956477246273,8956477246283) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (14836803/33554432:ℚ) (2743305254703,2743305254729) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw55,pw7,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (26638141/33554432:ℚ) (6936076647259,6936076647279) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (30832445/33554432:ℚ) (8745112985522,8745112985532) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32082115/33554432:ℚ) (9313523048599,9313523048606) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (22443837/33554432:ℚ) (5286666129022,5286666129048) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw55,pw36,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (27935381/33554432:ℚ) (7479015716531,7479015716549) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (30784875/33554432:ℚ) (8723737620581,8723737620592) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (19546773/33554432:ℚ) (4246676775115,4246676775142) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw36,pw36,![pw64,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_0011001 : Fin 3 → ℚ := ![(-1680137/8388608:ℚ), (-234341/2097152:ℚ), (-999473/4194304:ℚ)]

private def mixed_0011001 : ℚ := (344751/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw20,pw20,pw69] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private def box_0011010010 : RayRectangle := box_001101001.half false false

private def box_00110100100 : RayRectangle := box_0011010010.half true false

private theorem check_00110100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100100 :=
  adaptiveCornerCheck_omitted (r:=box_00110100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110100101 : RayRectangle := box_0011010010.half true true

private def box_001101001010 : RayRectangle := box_00110100101.half false false

private def pw70 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw71 := cornerPower qLo qHi (31144057/33554432:ℚ) (8885611173002,8885611173013) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (33241209/33554432:ℚ) (9852451821721,9852451821725) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (33867655/33554432:ℚ) (10148356075984,10148356075988) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw70,![pw71,pw72,pw73,pw71]⟩

private def pw74 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw74,pw74,pw75,pw74]⟩

private def pw76 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31343691/33554432:ℚ) (8976054880760,8976054880770) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (32916555/33554432:ℚ) (9700374935387,9700374935392) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (33668021/33554432:ℚ) (10053707503161,10053707503164) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (30819403/33554432:ℚ) (8739250700766,8739250700777) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw76,pw70,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (33181915/33554432:ℚ) (9824611736705,9824611736710) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (32657627/33554432:ℚ) (9579712879359,9579712879365) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33926949/33554432:ℚ) (10176530989130,10176530989135) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw81,pw82,pw83,pw82]⟩

private def pw84 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw85 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw85.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001101001010 : Fin 3 → ℚ := ![(7254733/16777216:ℚ), (21355/32768:ℚ), (-622317/524288:ℚ)]

private def mixed_001101001010 : ℚ := (-3611/8192:ℚ)

private def form_001101001010 : CornerBilinear := cornerBilinearOf 0 shift_001101001010 mixed_001101001010

private theorem check_001101001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001010) (cross:=mixed_001101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001010) (ps:=profiles) box_001101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw49,pw87,pw49] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001101001011 : RayRectangle := box_00110100101.half false true

private theorem check_001101001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001011 :=
  adaptiveCornerCheck_omitted (r:=box_001101001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9440428223900,9440428223913),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100101 :=
  adaptiveCornerCheck_split box_00110100101 false check_001101001010 check_001101001011

private theorem check_0011010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010010 :=
  adaptiveCornerCheck_split box_0011010010 true check_00110100100 check_00110100101

private def box_0011010011 : RayRectangle := box_001101001.half false true

private theorem check_0011010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010011 :=
  adaptiveCornerCheck_omitted (r:=box_0011010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_split box_001101001 false check_0011010010 check_0011010011

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def box_001101010 : RayRectangle := box_00110101.half true false

private theorem check_001101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101010 :=
  adaptiveCornerCheck_omitted (r:=box_001101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101011 : RayRectangle := box_00110101.half true true

private theorem check_001101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101011 :=
  adaptiveCornerCheck_omitted (r:=box_001101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_split box_00110101 true check_001101010 check_001101011

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw88 := cornerPower qLo qHi (4248479/4194304:ℚ) (10205490939924,10205490939928) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3724191/4194304:ℚ) (8282694097965,8282694097978) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4140129/4194304:ℚ) (9796055840239,9796055840243) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw88,pw89,pw90,pw89]⟩

private def pw91 := cornerPower qLo qHi (17832027/16777216:ℚ) (11014660157334,11014660157345) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (13637723/16777216:ℚ) (7200923468375,7200923468394) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15722405/16777216:ℚ) (9021995467473,9021995467483) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw91,pw92,pw93,pw92]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw45.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011011 : Fin 3 → ℚ := ![(5533045/8388608:ℚ), (968429/1048576:ℚ), (-5808261/4194304:ℚ)]

private def mixed_0011011 : ℚ := (-189491/262144:ℚ)

private def form_0011011 : CornerBilinear := cornerBilinearOf 0 shift_0011011 mixed_0011011

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011011) (cross:=mixed_0011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011011) (ps:=profiles) box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt12 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw31,pw49,pw19] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw94 := cornerPower qLo qHi (19545569/16777216:ℚ) (12738786575467,12738786575490) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (11156961/16777216:ℚ) (5238245928114,5238245928140) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (14008863/16777216:ℚ) (7513987693504,7513987693522) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw94,pw95,pw96,pw95]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw98 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00111 : Fin 3 → ℚ := ![(292371/4194304:ℚ), (442887/2097152:ℚ), (-6780179/8388608:ℚ)]

private def mixed_00111 : ℚ := (-59277/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt18 pt9 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw98,pw31,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw99 := cornerPower qLo qHi (10265825/33554432:ℚ) (1530259106199,1530259106221) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (23288607/33554432:ℚ) (5605506186021,5605506186046) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (43820257/33554432:ℚ) (15266406542333,15266406542380) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw99,pw100,pw99,pw101]⟩

private def pw102 := cornerPower qLo qHi (16459959/33554432:ℚ) (3233981926367,3233981926395) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (17094473/33554432:ℚ) (3433789876987,3433789877015) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw102,pw102,pw103,pw103]⟩

private def gap12Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(317257/16777216:ℚ), (482857/2097152:ℚ), (-1243571/2097152:ℚ)]

private def mixed_010 : ℚ := (-8489/65536:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw104,pw53,pw105] (by decide +kernel) (gx:=gap12Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw106 := cornerPower qLo qHi (13168807/33554432:ℚ) (2270820206565,2270820206591) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (21557415/33554432:ℚ) (4959573935853,4959573935880) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (20385625/33554432:ℚ) (4539135285016,4539135285043) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (11997017/33554432:ℚ) (1958999438717,1958999438741) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (6873631/8388608:ℚ) (7292810035233,7292810035251) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (4776479/8388608:ℚ) (4095874658450,4095874658478) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5709281/8388608:ℚ) (5434246359854,5434246359879) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (582175/8388608:ℚ) (145748748997,145748749004) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw110,pw111,pw112,pw113]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw46.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01100 : Fin 3 → ℚ := ![(442381/16777216:ℚ), (257069/1048576:ℚ), (-1556175/2097152:ℚ)]

private def mixed_01100 : ℚ := (-287591/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw114,pw114,pw54] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw115 := cornerPower qLo qHi (42632745/33554432:ℚ) (14615902832081,14615902832121) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (17466921/33554432:ℚ) (3553120844072,3553120844100) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (24476119/33554432:ℚ) (6065247266587,6065247266611) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw115,pw116,pw117,pw116]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(527641/8388608:ℚ), (828673/4194304:ℚ), (-6837601/8388608:ℚ)]

private def mixed_01101 : ℚ := (-21997/524288:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt19 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw53,pw68,pw69] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw119 := cornerPower qLo qHi (23158639/16777216:ℚ) (16668014612077,16668014612138) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6381423/16777216:ℚ) (2160871778228,2160871778254) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10395793/16777216:ℚ) (4683236528558,4683236528585) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw119,pw120,pw121,pw120]⟩

private def gap15Cap : ℚ := 4*(pw28.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw28 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(317257/16777216:ℚ), (56447/262144:ℚ), (-13080103/16777216:ℚ)]

private def mixed_0111 : ℚ := (-393381/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw17,pw45,pw29] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw123 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw124 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw123,pw123,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw125,pw126,pw126,pw126]⟩

private def gap17Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2497021/33554432:ℚ), (4788913/33554432:ℚ), (-23028671/33554432:ℚ)]

private def mixed_1 : ℚ := (-8181859/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw53,pw47,pw128] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10010101Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10011011Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10011010Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10010101Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

